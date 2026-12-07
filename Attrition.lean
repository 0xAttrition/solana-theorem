/-
  A Solana program that checks a theorem.

  There is a tournament on 18 vertices whose Copeland, Slater and Banks sets are pairwise disjoint.
  (139 vertices before: Laffond and Laslier 1991.)  https://doi.org/10.5281/zenodo.24909669

  No accounts, no state, no authority. Every call recomputes everything and fails if any step is wrong.
  Compiled to sBPF with lean-svm (https://github.com/aeyakovenko/lean-svm).

  Copeland: count every vertex's wins.
  Slater:   37 arc-disjoint 3-cycles, so every ranking has at least 37 arcs going back, and one ranking has exactly 37.
            In a ranking with exactly 37, each back arc lies in its own cycle of the list. All arcs into the top
            vertex v go back, so v would be in indeg(v) of the cycles. Every v other than 0 is in fewer.
  Banks:    a chain with nobody above it for each of the 12 members. For the other 6, every subset of the
            vertices they beat either contains a 3-cycle or has somebody above it.
-/
import LeanSVM

open LeanSVM

namespace Attrition

abbrev heap : Ptr := 0x300000000
abbrev full : UInt64 := 0x3ffff

/- Heap: 0 rows (u32 x 18), 72 cycles, 152 ranking, 168 Banks chains, 264 in-masks (u64 x 18),
   408 used arcs (u64 x 18), 552 cycle counts (u64 x 18), 696 vertex list (u64 x 18), 1024 subset table (u64 x 2048). -/

def writeData : SolanaM Unit := do
  storeU64 heap 0 0xfe3900011ef0
  storeU64 heap 8 0x11ec10003010b
  storeU64 heap 16 0xcc000000ec
  storeU64 heap 24 0x31f0600031f86
  storeU64 heap 32 0x2ec3400011e3b
  storeU64 heap 40 0x2f0340002f834
  storeU64 heap 48 0x41fd0002e234
  storeU64 heap 56 0x21fd000081fd
  storeU64 heap 64 0x1e13b0000fe32
  storeU64 heap 72 0x724083806500880
  storeU64 heap 80 0xc00f6022b03540
  storeU64 heap 88 0x43c227062c09c61
  storeU64 heap 96 0x7c4458096813062
  storeU64 heap 104 0x72c6f50c891c4c3
  storeU64 heap 112 0x518aa3918623603
  storeU64 heap 120 0x740cd599e932ce5
  storeU64 heap 128 0x8a50f81dcc3b527
  storeU64 heap 136 0x8454c5a5ac43948
  storeU64 heap 144 0x3dcd
  storeU64 heap 152 0xb5243041cc0
  storeU64 heap 160 0x31148f7362c
  storeU64 heap 168 0xfc002
  storeU64 heap 176 0x3e939803
  storeU64 heap 184 0x7c26
  storeU64 heap 192 0xfa408
  storeU64 heap 200 0x1f11149
  storeU64 heap 208 0x3e22316a
  storeU64 heap 216 0x1f1112c
  storeU64 heap 224 0x7cc5201cd
  storeU64 heap 232 0x7cc5201ee
  storeU64 heap 240 0x7cc5201af
  storeU64 heap 248 0x7dab52430
  storeU64 heap 256 0xf9011

@[inline] def row (i : UInt64) : SolanaM UInt64 := do
  let r ← loadU32 (heap + i * 4) 0
  return r.toUInt64
@[inline] def inn (i : UInt64) : SolanaM UInt64 := loadU64 (heap + i * 8) 264
@[inline] def bit (i : UInt64) : UInt64 := (1 : UInt64) <<< i
@[inline] def digit (w i : UInt64) : UInt64 := (w >>> (i * 5)) &&& 31

partial def popcount (x acc : UInt64) : UInt64 :=
  if x == 0 then acc else popcount (x &&& (x - 1)) (acc + 1)

/-- Vertices that beat `i`. -/
partial def inMask (i j acc : UInt64) : SolanaM UInt64 := do
  if j == 18 then return acc
  else
    let r ← row j
    inMask i (j + 1) (acc ||| (((r >>> i) &&& 1) <<< j))

/-- Every pair plays exactly once, nobody plays itself. -/
partial def checkTournament (i : UInt64) : SolanaM Unit := do
  if i == 18 then pure ()
  else
    let a ← inMask i 0 0
    storeU64 (heap + i * 8) 264 a
    let r ← row i
    SolanaM.require ((r &&& a) == 0) (Err.custom 1)
    SolanaM.require ((r ||| a) == (full ^^^ bit i)) (Err.custom 2)
    checkTournament (i + 1)

/-- Most wins: returns the winners as a mask. -/
partial def copeland (i best set : UInt64) : SolanaM UInt64 := do
  if i == 18 then return set
  else
    let r ← row i
    let w := popcount r 0
    if w > best then copeland (i + 1) w (bit i)
    else if w == best then copeland (i + 1) best (set ||| bit i)
    else copeland (i + 1) best set

/-- Use arc a -> b once, and count one cycle for `a`. -/
@[noinline] def useArc (a b : UInt64) : SolanaM Unit := do
  SolanaM.require (a < 18) (Err.custom 3)
  SolanaM.require (b < 18) (Err.custom 3)
  let r ← row a
  SolanaM.require ((r >>> b) &&& 1 == 1) (Err.custom 4)
  let u ← loadU64 (heap + a * 8) 408
  SolanaM.require ((u >>> b) &&& 1 == 0) (Err.custom 5)
  storeU64 (heap + a * 8) 408 (u ||| bit b)
  let c ← loadU64 (heap + a * 8) 552
  storeU64 (heap + a * 8) 552 (c + 1)

partial def cycles (k : UInt64) : SolanaM Unit := do
  if k == 37 then pure ()
  else
    let w ← loadU64 (heap + (k >>> 2) * 8) 72
    let t := w >>> ((k &&& 3) * 15)
    let a := t &&& 31
    let b := (t >>> 5) &&& 31
    let c := (t >>> 10) &&& 31
    useArc a b
    useArc b c
    useArc c a
    cycles (k + 1)

/-- Vertices that could still top a ranking with 37 back arcs. -/
partial def slaterTops (i set : UInt64) : SolanaM UInt64 := do
  if i == 18 then return set
  else
    let c ← loadU64 (heap + i * 8) 552
    let a ← inn i
    if c < popcount a 0 then slaterTops (i + 1) set
    else slaterTops (i + 1) (set ||| bit i)

/-- Back arcs of the ranking: for each vertex, the ones above it that it beats. -/
partial def backArcs (k above acc : UInt64) : SolanaM UInt64 := do
  if k == 18 then
    SolanaM.require (above == full) (Err.custom 6)
    return acc
  else
    let w ← loadU64 (heap + (k / 9) * 8) 152
    let v := digit w (k % 9)
    SolanaM.require (v < 18) (Err.custom 6)
    let r ← row v
    backArcs (k + 1) (above ||| bit v) (acc + popcount (r &&& above) 0)

/-- Follow one chain: each vertex is beaten by all earlier ones. Fails if somebody beats the whole chain. -/
partial def chain (w cand dom : UInt64) : SolanaM Unit := do
  let v := w &&& 31
  if v == 31 then SolanaM.require (dom == 0) (Err.custom 7)
  else
    SolanaM.require ((cand >>> v) &&& 1 == 1) (Err.custom 8)
    let r ← row v
    let a ← inn v
    chain (w >>> 5) (cand &&& r) (dom &&& a)

partial def banksIn (k set : UInt64) : SolanaM UInt64 := do
  if k == 12 then return set
  else
    let w ← loadU64 (heap + k * 8) 168
    chain w full full
    banksIn (k + 1) (set ||| bit (w &&& 31))

partial def listBits (m i n : UInt64) : SolanaM UInt64 := do
  if i == 18 then return n
  else if (m >>> i) &&& 1 == 1 then
    storeU64 (heap + n * 8) 696 i
    listBits m (i + 1) (n + 1)
  else listBits m (i + 1) n

/-- Which list positions below `n` the mask `r` contains. -/
partial def positions (r i n acc : UInt64) : SolanaM UInt64 := do
  if i == n then return acc
  else
    let v ← loadU64 (heap + i * 8) 696
    positions r (i + 1) n (acc ||| (((r >>> v) &&& 1) <<< i))

/-- Subsets s < 2^n of the vertices x beats, as bits over list positions. `top` is the highest one, 2^h, holding a vertex
    with out-mask `r`, in-mask `a`, and `ri` = the positions it beats.
    Table entry: who beats all of s (bits 0-17), members (20-37), everybody beaten by a member (40-57). 0 = s has a 3-cycle. -/
partial def subsets (s top h n r a ri : UInt64) : SolanaM Unit := do
  if s == top + top then
    if h + 1 == n then pure ()
    else
      let e ← loadU64 (heap + h * 8) 704
      let r' ← row e
      let a' ← inn e
      let ri' ← positions r' 0 n 0
      subsets s s (h + 1) n r' a' ri'
  else
    let rest := s ^^^ top
    let p ← loadU64 (heap + rest * 8) 1024
    if p == 0 then -- the rest already has a 3-cycle
      storeU64 (heap + s * 8) 1024 0
      subsets (s + 1) top h n r a ri
    else
      -- a new 3-cycle needs somebody the new vertex beats to beat somebody who beats the new vertex
      let q ← loadU64 (heap + (rest &&& ri) * 8) 1024
      if (q >>> 40) &&& (p >>> 20) &&& a == 0 then
        let e := (r ||| a) ^^^ full -- the new vertex itself, as a mask
        let next : UInt64 := (p &&& (a ||| (0xfffffffffffc0000 : UInt64))) ||| (e <<< 20) ||| (r <<< 40)
        SolanaM.require (next &&& full != 0) (Err.custom 9)
        storeU64 (heap + s * 8) 1024 next
        subsets (s + 1) top h n r a ri
      else
        storeU64 (heap + s * 8) 1024 0
        subsets (s + 1) top h n r a ri

/-- `x` tops no maximal chain. -/
@[noinline] def notBanks (x : UInt64) : SolanaM Unit := do
  let a ← inn x
  SolanaM.require (a != 0) (Err.custom 9)
  let r ← row x
  let n ← listBits r 0 0
  SolanaM.require (n >= 1) (Err.custom 10)
  SolanaM.require (n <= 11) (Err.custom 10)
  storeU64 heap 1024 a
  let e ← loadU64 heap 696
  let re ← row e
  let ae ← inn e
  let ri ← positions re 0 n 0
  subsets 1 1 0 n re ae ri

partial def banksOut (i set : UInt64) : SolanaM Unit := do
  if i == 18 then pure ()
  else if (set >>> i) &&& 1 == 1 then banksOut (i + 1) set
  else
    notBanks i
    banksOut (i + 1) set

def entrypoint (_input : Ptr) : SolanaM Unit := do
  writeData
  checkTournament 0
  log "18 players, all 153 games checked"
  let co ← copeland 0 0 0
  SolanaM.require (co == 0x2) (Err.custom 11)
  log "copeland winners: {1}"
  cycles 0
  let sl ← slaterTops 0 0
  let back ← backArcs 0 0 0
  SolanaM.require (back == 37) (Err.custom 12)
  SolanaM.require (sl == 0x1) (Err.custom 13)
  log "slater winners: {0}"
  let ba ← banksIn 0 0
  banksOut 0 ba
  SolanaM.require (ba == 0x3f74c) (Err.custom 14)
  log "banks winners: {2,3,6,8,9,10,12,13,14,15,16,17}"
  SolanaM.require ((co &&& sl) ||| (co &&& ba) ||| (sl &&& ba) == 0) (Err.custom 15)
  log "no winner in common. old record: 139 players (1991). QED"

end Attrition
