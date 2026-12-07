# Solana programs that check theorems

## 18 vertices

There is a tournament on 18 vertices whose Copeland, Slater and Banks sets are pairwise disjoint. The previous example had 139 (Laffond and Laslier 1991).

Every call checks the whole thing on chain and fails if any step is wrong. No accounts, no state, no admin. Written in Lean 4, compiled with [lean-svm](https://github.com/aeyakovenko/lean-svm).

| | |
|---|---|
| Program | [`5LjGrzfzd7KDpnWUU2nSzJCN5mmjETu7C7APxEoGvPdF`](https://solscan.io/account/5LjGrzfzd7KDpnWUU2nSzJCN5mmjETu7C7APxEoGvPdF), upgrade authority removed |
| First run | [`37v4Jw77...`](https://solscan.io/tx/37v4Jw77ieuX12fMczjNcneXQgfKJUzQPc3iTyMHxvw9pu3SYrRtp7vob9HLRUXzf1P3mG3CMbDo37YViAEkLVjA) |
| Size | 7,224 bytes |
| Cost per run | 146,489 compute units |
| Build | lean-svm `dd12ad9`, `--certify` |
| sha256 | `42550935e184008caca51e24cd604a2837730a749121c5304570cc21593b7758` |

### What it checks

- **Copeland.** Counts every vertex's wins. Vertex 1 has the most.
- **Slater.** The program holds 37 arc-disjoint 3-cycles, so every ranking has at least 37 arcs going back, and a ranking with exactly 37. In any such ranking each back arc is in its own cycle. All arcs into the top vertex go back, so the top vertex must be in as many cycles as it has losses. Only vertex 0 is.
- **Banks.** For each of the 12 members, a chain nobody beats in full. For the other 6, all subsets of the vertices they beat: each one has a 3-cycle or is beaten by somebody.

That the theorem is true is also proved in Lean, separately: [triple-disjoint-tournament](https://github.com/0xAttrition/triple-disjoint-tournament). There is no proof that this program is equivalent to that one.

## 177 and 204 vertices

There is a tournament on 177 vertices whose Copeland, Slater, bipartisan and Banks sets are pairwise disjoint, and one on 204 vertices where the Markov set is disjoint from those four too.

One program checks both. Same rules: no accounts, no state, no admin.

| | |
|---|---|
| Program | [`7Lj8BRsQUJdHmGnGYWRLyi52Auu2QSJhr4xnHFt1JCDT`](https://solscan.io/account/7Lj8BRsQUJdHmGnGYWRLyi52Auu2QSJhr4xnHFt1JCDT), upgrade authority removed |
| First run | [`4wV9rX39...`](https://solscan.io/tx/4wV9rX39GefQUpzCrPZjEx7KsAMKvByavZnrFiEFVDJYYwW2b1veMhjZmzo8wqBd2WCo3u9HbD519UXaD5Lt9hce) |
| Size | 17,080 bytes |
| Cost per run | 823,607 compute units, so the transaction has to raise the default limit |
| Build | lean-svm `dd12ad9`, `--certify` |
| sha256 | `a7fadbe2369188d0513dcab6ecd575beb43415d363a950cbb72cac7f041bfe0c` |

Both tournaments are a small tournament with each vertex replaced by a block. The program works on the blocks. The steps from blocks to single vertices are proved in Lean, not on chain: [four-way-disjoint-tournament](https://github.com/0xAttrition/four-way-disjoint-tournament), [five-way-disjoint-tournament](https://github.com/0xAttrition/five-way-disjoint-tournament). The comment at the top of `FiveWay.lean` says what is checked for each set.

## Build

Put `Attrition.lean` in a lean-svm checkout, add it to `lakefile.toml` as a `lean_lib`, then:

```bash
lake build Attrition
lake exe lean-svm build Attrition Attrition.entrypoint -o attrition.so --certify
```

`FiveWay.lean` builds the same way, with `FiveWay.entrypoint`.

Run it locally in LiteSVM:

```bash
cargo run --release --manifest-path runner/Cargo.toml attrition.so
```

Made with AI (Claude Opus 5.5).
