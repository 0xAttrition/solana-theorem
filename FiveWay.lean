/-
  A Solana program that checks two theorems.

  1. There is a tournament on 177 vertices whose Copeland, Slater, bipartisan and Banks sets are pairwise disjoint.
     https://doi.org/10.5281/zenodo.24912573
  2. There is a tournament on 204 vertices whose Copeland, Slater, bipartisan, Banks and Markov sets are pairwise disjoint.
     https://doi.org/10.5281/zenodo.24946993

  No accounts, no state, no authority. Every call recomputes everything and fails if any step is wrong.
  Compiled to sBPF with lean-svm (https://github.com/aeyakovenko/lean-svm).

  Both tournaments are a small tournament Q (11 or 12 vertices) with every vertex replaced by a block.
  Blocks 2, 3 and 4 are copies of the 36-vertex tournament of Brandt and Grundbacher. A block of odd size m is Z_m with
  a beating a+1, ..., a+(m-1)/2. In the block of size 32, a beats a+1, ..., a+15, and a+16 beats a for a < 16. The block
  of size 18 is a regular Z_17 plus one vertex. The steps from blocks to single vertices are proved in the Lean repositories.

  Copeland:   count wins. Vertex 1 has the most.
  Slater:     one ranking of the blocks with block 0 on top, then a search over all rankings with another block on top,
              cut off once a ranking is worse. None is as good.
  Bipartisan: in Q, every block beats exactly one of blocks 2, 3, 4. In the 36-vertex tournament, every vertex beats exactly
              4 of the first 9. So playing those 27 vertices evenly is optimal, and everybody else loses to it.
  Banks:      for each winner above, every chain below it has somebody who beats the whole chain.
  Markov:     the exact stationary distribution in integers, checked against every balance equation. Q is strongly
              connected, so it is the only one. The vertex of block 5 has the largest entry.
-/
import LeanSVM

open LeanSVM

namespace FiveWay

abbrev heap : Ptr := 0x300000000

/- Heap: 0 rows (u64 x 36), 288 in-masks (u64 x 36), 576 block sizes (u64 x 12), 672 and 1184 sizes of block sets (u64 x 64),
   1696 packed input, 2048 Slater table (u32 x 4096), 18432 stationary distribution (31 x 6 limbs),
   20640 block totals (12 x 6 limbs), 22016 stack of the Banks search. -/

def data36 : SolanaM Unit := do
  storeU64 heap 0 0x3927fe3a
  storeU64 heap 8 0x1c24bfe3c
  storeU64 heap 16 0xe0493fe39
  storeU64 heap 24 0x24ffc0fd0
  storeU64 heap 32 0x497fc71e0
  storeU64 heap 40 0x927ff81c8
  storeU64 heap 48 0xff81c9287
  storeU64 heap 56 0xff8e12507
  storeU64 heap 64 0xfff024847
  storeU64 heap 72 0x490fc75b0
  storeU64 heap 80 0x497e07970
  storeU64 heap 88 0x4971c72f0
  storeU64 heap 96 0x920ffa1a8
  storeU64 heap 104 0x927e3c168
  storeU64 heap 112 0x9271f90e8
  storeU64 heap 120 0x248fd0f98
  storeU64 heap 128 0x24fe20f58
  storeU64 heap 136 0x24f1c8ed8
  storeU64 heap 144 0x1f8e92586
  storeU64 heap 152 0xfc0f12585
  storeU64 heap 160 0xe38e52583
  storeU64 heap 168 0x1ff424946
  storeU64 heap 176 0xfc7824945
  storeU64 heap 184 0xe3f224943
  storeU64 heap 192 0x1fa1c92c6
  storeU64 heap 200 0xfc41c92c5
  storeU64 heap 208 0xe391c92c3
  storeU64 heap 216 0x1d2487e36
  storeU64 heap 224 0x1e24bf02e
  storeU64 heap 232 0x1ca4b8e1e
  storeU64 heap 240 0xe84907e35
  storeU64 heap 248 0xf0493f02d
  storeU64 heap 256 0xe44938e1d
  storeU64 heap 264 0x439247e33
  storeU64 heap 272 0x83927f02b
  storeU64 heap 280 0x239278e1b

def data177 : SolanaM Unit := do
  storeU64 heap 1696 0x3a67d3469365270
  storeU64 heap 1704 0x1a4405167710148
  storeU64 heap 1712 0x2b3
  storeU64 heap 1720 0x172424240101
  storeU64 heap 1728 0x112030115
  storeU64 heap 1736 0xa8635279140

def data204 : SolanaM Unit := do
  storeU64 heap 1696 0xa47db07ebce88ca
  storeU64 heap 1704 0xdabc73d106888d1
  storeU64 heap 1712 0x444031
  storeU64 heap 1720 0x12424240101
  storeU64 heap 1728 0x200101011b1f
  storeU64 heap 1736 0xa962b4875310

def dataPi : SolanaM Unit := do
  storeU64 heap 21216 0x47ff570eaf434a90
  storeU64 heap 21224 0x27b2ee75b84b2c82
  storeU64 heap 21232 0x116a3e8f0d49b8f
  storeU64 heap 21240 0xffeb4eceb9652720
  storeU64 heap 21248 0xd7227ad77d40e2b0
  storeU64 heap 21256 0x11b3dd03426e588
  storeU64 heap 21264 0xf5251bfb0dcf70b0
  storeU64 heap 21272 0x88ab874fb84d9af3
  storeU64 heap 21280 0x112b5ab2fba12fe
  storeU64 heap 21288 0x64165bbee5dfa9c4
  storeU64 heap 21296 0x46417161d0c8b905
  storeU64 heap 21304 0x10d1104bf3a6bfb
  storeU64 heap 21312 0xa27a4e908be7f7ac
  storeU64 heap 21320 0x7db516c44d7152
  storeU64 heap 21328 0x11de1a8ac27168f
  storeU64 heap 21336 0x8bb363cf7cce8fe4
  storeU64 heap 21344 0xbfe634b3d09a3eb3
  storeU64 heap 21352 0x11e11bc79a62fa5
  storeU64 heap 21360 0x5840eab871b90e08
  storeU64 heap 21368 0xac5f403c7b75a35c
  storeU64 heap 21376 0x7a5bccf4d6a0f9
  storeU64 heap 21384 0x6471c0b05cdc4c60
  storeU64 heap 21392 0xb70f689f7ecca58f
  storeU64 heap 21400 0x85bcae345aab58
  storeU64 heap 21408 0x3cad4e87d6a553c
  storeU64 heap 21416 0x8bbd5b9074862947
  storeU64 heap 21424 0xbba20a5e29de8b
  storeU64 heap 21432 0xf9ff77a90395de8c
  storeU64 heap 21440 0xedd89513126a76ee
  storeU64 heap 21448 0xb0b1ba43762f89
  storeU64 heap 21456 0xe5a2933853eeadc
  storeU64 heap 21464 0x55377852a857d72b
  storeU64 heap 21472 0x3f9eeb82c7c67a
  storeU64 heap 21480 0x27cfcb84417ef26b
  storeU64 heap 21488 0xa9d547ca9eaf2eef
  storeU64 heap 21496 0x101de3b420abd76
  storeU64 heap 21504 0x52bab1fb475d48a8
  storeU64 heap 21512 0xe18186f016159ba
  storeU64 heap 21520 0x106390c21ebcc50
  storeU64 heap 21528 0x98872477d5f7db1c
  storeU64 heap 21536 0x65443924944e0621
  storeU64 heap 21544 0x1011ba3d32c728f
  storeU64 heap 21552 0x94f7984e49dd2da4
  storeU64 heap 21560 0xa1365f4555f67de9
  storeU64 heap 21568 0x11095acbbf5a464
  storeU64 heap 21576 0x5e7d9e397350a174
  storeU64 heap 21584 0xfe4ef07f4453e262
  storeU64 heap 21592 0x7fba2bdea6707c
  storeU64 heap 21600 0x4c550f89fd962a4f
  storeU64 heap 21608 0xaf57dc308e8f2f6d
  storeU64 heap 21616 0x7fbf4723731dae
  storeU64 heap 21624 0x5c5341a013532544
  storeU64 heap 21632 0xde827c0d763ddea2
  storeU64 heap 21640 0x7fc44cccaa6d09
  storeU64 heap 21648 0x2eb2cddbe0c5117f
  storeU64 heap 21656 0xe29521bc66c9ee62
  storeU64 heap 21664 0x7fc93d35babd32
  storeU64 heap 21672 0xb5a91a6b51f5a314
  storeU64 heap 21680 0xe6968b8e8840a2e5
  storeU64 heap 21688 0x7fce18b88f8af9
  storeU64 heap 21696 0xbb732202f8495eaf
  storeU64 heap 21704 0xffaf35371b6936ce
  storeU64 heap 21712 0x7fd2dfad97d668
  storeU64 heap 21720 0xdec3580621275ae4
  storeU64 heap 21728 0x3819f9b0773e9bd7
  storeU64 heap 21736 0x7fd7926bcc6cc3
  storeU64 heap 21744 0xbbacace109dfd1df
  storeU64 heap 21752 0xe4381caba4999a7
  storeU64 heap 21760 0x7fdc3148b617e7
  storeU64 heap 21768 0xdefbef67eebf8cb4
  storeU64 heap 21776 0x2bcbfb60291c3ee
  storeU64 heap 21784 0x7fe0bc9873b385
  storeU64 heap 21792 0x5656944574dd2b0f
  storeU64 heap 21800 0xf32b862093b4c550
  storeU64 heap 21808 0x7fe534adc02898
  storeU64 heap 21816 0x8c3f97bbe17d7884
  storeU64 heap 21824 0x2bcb3eaf77126fed
  storeU64 heap 21832 0x7fe999d9f84f93
  storeU64 heap 21840 0x4f0504eca52e2a3f
  storeU64 heap 21848 0x4c358c860a83b666
  storeU64 heap 21856 0x7fedec6d20b99c
  storeU64 heap 21864 0x10afe8e7b6085e54
  storeU64 heap 21872 0x56ee7e1999677aa6
  storeU64 heap 21880 0x7ff22cb5eb615d
  storeU64 heap 21888 0x6340b3f5e6578f6f
  storeU64 heap 21896 0x85719a3a96107902
  storeU64 heap 21904 0x7ff65b01bd43b3
  storeU64 heap 21912 0x5db5b6e63bef7e24
  storeU64 heap 21920 0xc41cdbf9b4a18417
  storeU64 heap 21928 0x7ffa779cb3e0b5
  storeU64 heap 21936 0x6f87ff9b96761a9f
  storeU64 heap 21944 0xa356aea8efd628f
  storeU64 heap 21952 0x7ffe82d1aaa570

@[inline] def get (base i : UInt64) : SolanaM UInt64 := loadU64 (heap + base + i * 8) 0
@[inline] def put (base i v : UInt64) : SolanaM Unit := storeU64 (heap + base + i * 8) 0 v
@[inline] def bit (i : UInt64) : UInt64 := (1 : UInt64) <<< i

partial def popcount (x acc : UInt64) : UInt64 :=
  if x == 0 then acc else popcount (x &&& (x - 1)) (acc + 1)

partial def inMask (n i j acc : UInt64) : SolanaM UInt64 := do
  if j == n then return acc
  else
    let r ← get 0 j
    inMask n i (j + 1) (acc ||| (((r >>> i) &&& 1) <<< j))

/-- Every pair plays exactly once, nobody plays itself. -/
@[noinline] partial def checkTournament (n i : UInt64) : SolanaM Unit := do
  if i == n then pure ()
  else
    let a ← inMask n i 0 0
    put 288 i a
    let r ← get 0 i
    SolanaM.require ((r &&& a) == 0) (Err.custom 1)
    SolanaM.require ((r ||| a) == ((bit n - 1) ^^^ bit i)) (Err.custom 2)
    checkTournament n (i + 1)

/-- Does somebody in `dom` beat all of `cand`? -/
partial def beaten (n cand dom b : UInt64) : SolanaM Bool := do
  if b == n then return false
  else if (dom >>> b) &&& 1 == 1 then
    let r ← get 0 b
    if cand &&& r == cand then return true
    else beaten n cand dom (b + 1)
  else beaten n cand dom (b + 1)

/-- Push every way to make the chain one longer. -/
partial def extend (n cand dom y sp : UInt64) : SolanaM UInt64 := do
  if y == n then return sp
  else if (cand >>> y) &&& 1 == 1 then
    let r ← get 0 y
    let a ← get 288 y
    put 22016 sp (cand &&& r)
    put 22024 sp (dom &&& a)
    extend n cand dom (y + 1) (sp + 2)
  else extend n cand dom (y + 1) sp

/-- Stack entries: who the whole chain beats, and who beats the whole chain. The second must never run empty. -/
partial def search (n sp : UInt64) : SolanaM Unit := do
  if sp == 0 then pure ()
  else
    SolanaM.require (sp < 1000) (Err.custom 3)
    let cand ← get 22000 sp
    let dom ← get 22008 sp
    SolanaM.require (dom != 0) (Err.custom 4)
    let done ← beaten n cand dom 0
    if done then search n (sp - 2)
    else
      let sp' ← extend n cand dom 0 (sp - 2)
      search n sp'

/-- None of the vertices in `set` is in the Banks set. -/
@[noinline] partial def notBanks (n set v : UInt64) : SolanaM Unit := do
  if v == n then pure ()
  else if (set >>> v) &&& 1 == 1 then
    let r ← get 0 v
    let a ← get 288 v
    put 22016 0 r
    put 22016 1 a
    search n 2
    notBanks n set (v + 1)
  else notBanks n set (v + 1)

/-- The 36-vertex block: the first 9 have 19 wins, the others 17, and everybody beats exactly 4 of the first 9. -/
partial def check36 (i : UInt64) : SolanaM Unit := do
  if i == 36 then pure ()
  else
    let r ← get 0 i
    SolanaM.require (popcount (r &&& 0x1ff) 0 == 4) (Err.custom 5)
    SolanaM.require (popcount r 0 == (if i < 9 then 19 else 17)) (Err.custom 6)
    check36 (i + 1)

/-- Unpack rows and block sizes of Q. -/
partial def unpack (i : UInt64) : SolanaM Unit := do
  if i == 12 then pure ()
  else
    let q ← get 1696 (i / 5)
    put 0 i ((q >>> ((i % 5) * 12)) &&& 0xfff)
    let w ← get 1720 (i / 6)
    put 576 i ((w >>> ((i % 6) * 8)) &&& 0xff)
    unpack (i + 1)

/-- Table of the total size of every set of blocks i, ..., i+5. -/
@[noinline] partial def sums (base i k s : UInt64) : SolanaM Unit := do
  if s == bit k then
    if k == 5 then pure () else sums base i (k + 1) 0
  else
    let w ← get 576 (i + k)
    let p ← get base s
    put base (s + bit k) (p + w)
    sums base i k (s + 1)

@[inline] def size (m : UInt64) : SolanaM UInt64 := do
  let a ← get 672 (m &&& 63)
  let b ← get 1184 (m >>> 6)
  return a + b

/-- Everybody outside block 1 has fewer wins than `best`. Inside a block of size w nobody has more than w / 2 wins, 19 if w = 36. -/
partial def copeland (n i best : UInt64) : SolanaM Unit := do
  if i == n then pure ()
  else if i == 1 then copeland n 2 best
  else
    let r ← get 0 i
    let s ← size r
    let w ← get 576 i
    SolanaM.require (s + (if w == 36 then 19 else w / 2) < best) (Err.custom 7)
    copeland n (i + 1) best

partial def bipartisan (n i : UInt64) : SolanaM Unit := do
  if i == n then pure ()
  else
    let r ← get 0 i
    SolanaM.require (popcount (r &&& 0x1c) 0 == 1) (Err.custom 8)
    bipartisan n (i + 1)

/-- Results between blocks that the given ranking contradicts. -/
partial def ranking (n w above acc : UInt64) (k : UInt64) : SolanaM UInt64 := do
  if k == n then
    SolanaM.require (above == bit n - 1) (Err.custom 9)
    return acc
  else
    let v := w &&& 15
    SolanaM.require (v < n) (Err.custom 9)
    let r ← get 0 v
    let s ← size (r &&& above)
    let z ← get 576 v
    ranking n (w >>> 4) (above ||| bit v) (acc + z * s) (k + 1)

/-- `s` is ranked on top at cost `g`. Try every next block, keep what costs at most `best`. Table entries are cost + 1. -/
partial def next (n s g v best : UInt64) : SolanaM Unit := do
  if v == n then pure ()
  else if (s >>> v) &&& 1 == 1 then next n s g (v + 1) best
  else
    let a ← get 288 v
    let m ← size (a &&& (s ^^^ 0xfff))
    let z ← get 576 v
    let c := g + z * m
    if c <= best then
      let t := heap + (s ||| bit v) * 4
      let old ← loadU32 t 2048
      if old == 0 || c < old.toUInt64 then
        storeU32 t 2048 (c + 1).toUInt32
        next n s g (v + 1) best
      else next n s g (v + 1) best
    else next n s g (v + 1) best

partial def rankings (n s best : UInt64) : SolanaM Unit := do
  let g ← loadU32 (heap + s * 4) 2048
  if s == bit n - 1 then SolanaM.require (g == 0) (Err.custom 10)
  else if g == 0 then rankings n (s + 1) best
  else
    storeU32 (heap + s * 4) 2048 0
    next n s (g.toUInt64 - 1) 0 best
    rankings n (s + 1) best

/-- Copeland = block 1, Slater = block 0, bipartisan = 9 vertices in each of blocks 2, 3, 4, and Banks contains nobody in `out`. -/
@[noinline] def check (n total out : UInt64) : SolanaM Unit := do
  unpack 0
  checkTournament n 0
  sums 672 0 0 0
  sums 1184 6 0 0
  let t ← size (bit n - 1)
  SolanaM.require (t == total) (Err.custom 11)
  let w ← get 1720 0
  SolanaM.require (w &&& 0xffffffffff == 0x2424240101) (Err.custom 12)
  let r ← get 0 1
  let best ← size r
  copeland n 0 best
  bipartisan n 0
  let o ← get 1736 0
  SolanaM.require (o &&& 15 == 0) (Err.custom 13)
  let c ← ranking n o 0 0 0
  next n 0 0 1 c
  rankings n 1 c
  notBanks n out 0

/-- Blocks reachable from `s` by following wins (base 0) or losses (base 288). -/
partial def reach (base s i : UInt64) : SolanaM UInt64 := do
  if i == 144 then return s
  else
    let v := i % 12
    let r ← get base v
    reach base (if (s >>> v) &&& 1 == 1 then s ||| r else s) (i + 1)

@[inline] def pi (v l : UInt64) : SolanaM UInt64 := get 18432 (v * 6 + l)

/-- Split the distribution into 32-bit limbs. -/
partial def limbs (i : UInt64) : SolanaM Unit := do
  if i == 93 then pure ()
  else
    let x ← get 21216 i
    put 18432 (i + i) (x &&& 0xffffffff)
    put 18440 (i + i) (x >>> 32)
    limbs (i + 1)

/-- Total of every block, limb by limb. -/
partial def totals (i : UInt64) : SolanaM Unit := do
  if i == 72 then pure ()
  else
    let b := i / 6
    let x ← get 18432 i
    let w ← get 576 b
    if b >= 2 && b <= 4 then
      let y ← get 18912 i
      put 20640 i (9 * x + 27 * y)
      totals (i + 1)
    else
      put 20640 i ((if b == 11 then 16 else w) * x)
      totals (i + 1)

partial def inflow (r l j acc : UInt64) : SolanaM UInt64 := do
  if j == 12 then return acc
  else if (r >>> j) &&& 1 == 1 then
    let x ← get 20640 (j * 6 + l)
    inflow r l (j + 1) (acc + x)
  else inflow r l (j + 1) acc

/-- One balance equation: weight of everybody it beats = losses * own weight. Limb by limb with carries.
    `v` is the unknown, `b` its block, `lose` its losses, `cl`, `cr` the carries.
    For blocks 2, 3, 4 the wins inside are 4 of the first 9 and 15 or 13 of the others. -/
@[noinline] partial def balance (v b lose l cl cr : UInt64) : SolanaM Unit := do
  if l == 6 then SolanaM.require (cl == cr) (Err.custom 14)
  else
    let r ← get 0 b
    let s ← inflow r l 0 0
    let x ← pi v l
    if b >= 2 && b <= 4 then
      let p ← pi b l
      let q ← pi (b + 10) l
      let left := cl + s + 4 * p + (if v == b then 15 else 13) * q
      let right := cr + lose * x
      SolanaM.require ((left &&& 0xffffffff) == (right &&& 0xffffffff)) (Err.custom 15)
      balance v b lose (l + 1) (left >>> 32) (right >>> 32)
    else
      let w ← get 576 b
      let left := cl + s + (w / 2) * x
      let right := cr + lose * x
      SolanaM.require ((left &&& 0xffffffff) == (right &&& 0xffffffff)) (Err.custom 15)
      balance v b lose (l + 1) (left >>> 32) (right >>> 32)

/-- Blocks 0 to 10, and the second kind of vertex in blocks 2, 3, 4. -/
partial def balances (v : UInt64) : SolanaM Unit := do
  if v == 15 then pure ()
  else if v == 11 then balances 12
  else
    let b := if v >= 12 then v - 10 else v
    let r ← get 0 b
    let s ← size r
    let w ← get 576 b
    let wins := s + (if b >= 2 && b <= 4 then (if v == b then 19 else 17) else w / 2)
    balance v b (203 - wins) 0 0 0
    balances (v + 1)

/-- Entry of vertex a + k (k = 1..15, wrapping) is x or K - x. Adds up the x with a plus sign (`half` = 0) or a minus sign (1). -/
partial def window (a l k half acc : UInt64) : SolanaM UInt64 := do
  if k == 16 then return acc
  else
    let v := (a + k) &&& 31
    if v >>> 4 == half then
      let x ← pi (15 + (v &&& 15)) l
      window a l (k + 1) half (acc + x)
    else window a l (k + 1) half acc

/-- Balance of vertex a of block 11 (0 to 31). Vertex v < 16 has entry x(v), vertex v + 16 has K - x(v).
    Minus signs are moved to the other side. -/
partial def balance11 (a lose l cl cr : UInt64) : SolanaM Unit := do
  if l == 6 then SolanaM.require (cl == cr) (Err.custom 14)
  else
    let r ← get 0 11
    let s ← inflow r l 0 0
    let p ← window a l 1 0 0
    let m ← window a l 1 1 0
    let x ← pi (15 + (a &&& 15)) l
    let k ← pi 11 l
    if a < 16 then -- a of the 15 vertices after it are in the second half
      let left := cl + s + p + a * k
      let right := cr + m + lose * x
      SolanaM.require ((left &&& 0xffffffff) == (right &&& 0xffffffff)) (Err.custom 16)
      balance11 a lose (l + 1) (left >>> 32) (right >>> 32)
    else -- 31 - a of them are, and it also beats a - 16
      let left := cl + s + p + (31 - a) * k + x + lose * x
      let right := cr + m + lose * k
      SolanaM.require ((left &&& 0xffffffff) == (right &&& 0xffffffff)) (Err.custom 16)
      balance11 a lose (l + 1) (left >>> 32) (right >>> 32)

partial def block11 (a : UInt64) : SolanaM Unit := do
  if a == 32 then pure ()
  else
    let r ← get 0 11
    let s ← size r
    balance11 a (203 - s - (if a < 16 then 15 else 16)) 0 0 0
    block11 (a + 1)

/-- Second half of block 11: K - x is positive and below the largest entry. K's top limb minus x's is at most one off. -/
partial def ring (a k m : UInt64) : SolanaM Unit := do
  if a == 16 then pure ()
  else
    let x ← pi (15 + a) 5
    SolanaM.require (x + 1 < k) (Err.custom 17)
    SolanaM.require (k - x < m) (Err.custom 18)
    ring (a + 1) k m

/-- The entry of block 5 is the largest, and all are positive. The top limb is enough to see it. -/
partial def largest (v m : UInt64) : SolanaM Unit := do
  if v == 31 then pure ()
  else if v == 5 || v == 11 then largest (v + 1) m
  else
    let x ← pi v 5
    SolanaM.require (x != 0) (Err.custom 17)
    SolanaM.require (x < m) (Err.custom 18)
    largest (v + 1) m

def markov : SolanaM Unit := do
  let f ← reach 0 1 0
  let g ← reach 288 1 0
  SolanaM.require (f &&& g == 0xfff) (Err.custom 19)
  dataPi
  limbs 0
  totals 0
  balances 0
  block11 0
  let m ← pi 5 5
  largest 0 m
  let k ← pi 11 5
  ring 0 k m

def entrypoint (_input : Ptr) : SolanaM Unit := do
  data36
  checkTournament 36 0
  check36 0
  notBanks 36 0x1ff 0
  data177
  check 11 177 3
  log "177 players: copeland, slater, bipartisan and banks have no winner in common"
  data204
  check 12 204 0x23
  markov
  log "204 players: copeland, slater, bipartisan, banks and markov have no winner in common. QED"

end FiveWay
