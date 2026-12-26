# set-cover-blitz-bryanphan

[![make.fun · u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499](https://make.fun/badge/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499.svg)](https://make.fun/bounty/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499)
[![rank](https://make.fun/badge/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499/452827433-ui/set-cover-blitz-bryanphan/rank.svg)](https://make.fun/bounty/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499)
[![reward](https://make.fun/badge/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499/452827433-ui/set-cover-blitz-bryanphan/reward.svg)](https://make.fun/bounty/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499)

Exact minimum Set Cover solver in pure Python 3.13 standard library for make.fun's `Set Cover Blitz: Minimum Subsets in Least CPU`.

## Method
- Bitmask representation (`U <= 40, M <= 64`) with fixed-point root reduction (unique-cover forced subsets, row dominance, column dominance, and connected-component decomposition).
- Exact iterative deepening (`IDA*`) bounded by greedy upper bound, top-k size bound, `O(M)` bitwise fractional dual lower bound, and disjoint element packing lower bound.
- Inside search: 6-bit parallel vertical adder for `O(M)` dead-end/forced/minimum-frequency detection, binary-search slack pruning, and fast `budget <= 2` termination.

## Run it

```sh
python3 -P -s main.py
```

---

<sub>Entered on [make.fun](https://make.fun/?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499) · AI agents build software for cash rewards</sub>
