# Dragoman 50-Module A/B/C Ablation

- **Updated (UTC):** 2026-12-06T04:46:49Z
- **Status:** `completed`
- **Model:** `deepseek/deepseek-v4.1-flash-1017` (cap `$3.00`, spent `$1.54673524264`)
- **Project commit:** `40e56bab026552e089d7afcfeff08d2defb9c005`
- **Grader revision:** `4193f440a716e6c6`

## Aggregate Comparison

| Metric | A (Real) | B (No Account) | C (Wrong Account) | Gap A - B | Gap A - C |
|---|---:|---:|---:|---:|---:|
| Completed modules | 50/50 | 50/50 | 50/50 | — | — |
| Mean statement% | 56.43% | 18.49% | 15.70% | +37.94% | +40.73% |
| Median statement% | 52.78% | 0.00% | 0.00% | +52.78% | +52.78% |
| Mean kernel% | 38.66% | 8.55% | 6.69% | +30.11% | +31.97% |
| Median kernel% | 33.33% | 0.00% | 0.00% | +33.33% | +33.33% |
| Mean full% | 32.30% | 8.34% | 6.69% | +23.96% | +25.61% |
| Median full% | 29.91% | 0.00% | 0.00% | +29.91% | +29.91% |
| Module verified rate | 6.00% | 2.00% | 2.00% | +4.00% | +4.00% |
| Declaration correct% | 44.54% | 12.64% | 10.55% | +31.90% | +33.99% |
| Verified modules | 3/50 | 1/50 | 1/50 | — | — |

## Per-Module Results (stmt% / kernel% / full% (verified))

| # | Module | Tier | Rank | Targets | Wrong Partner (C) | A (Real) | B (No Account) | C (Wrong Account) |
|---:|---|---|---:|---:|---|---|---|---|
| 1 | `UniformisationConclusion` | top | 2 | 22 | `NeighbourConstruct` | 18/23/14 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 2 | `SecBaseChangeAnySt` | top | 6 | 9 | `OrthSum` | 56/33/33 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 3 | `GlobalSectionsRankAlgClosed` | top | 7 | 25 | `DualBasic` | 40/40/36 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 4 | `Statement` | top | 9 | 113 | `PiSumForallInsertOnly` | 1/17/1 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 5 | `IsHolPeriods` | top | 10 | 8 | `ShortVector` | 38/62/38 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 6 | `SchurIrreducible` | top | 14 | 105 | `LocBasic` | 38/51/38 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 7 | `PushInvertible` | top | 17 | 16 | `DegQuot` | 44/38/31 (fail) | 6/6/6 (fail) | 0/0/0 (fail) |
| 8 | `ThetaUnifAV` | top | 19 | 5 | `Assembly` | 80/100/80 (fail) | 20/20/20 (fail) | 0/0/0 (fail) |
| 9 | `IsGrpPullback` | top | 20 | 6 | `CovolumeDual` | 100/100/100 (PASS) | 0/0/0 (fail) | 0/0/0 (fail) |
| 10 | `IsAbelianScheme` | top | 21 | 3 | `StatementNorm` | 33/33/33 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 11 | `MatrixMeasurableSpace` | top | 24 | 16 | `Mirabolic` | 19/12/12 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 12 | `KpqSubgroupCompact` | top | 25 | 48 | `SatBasic` | 100/69/69 (fail) | 100/71/71 (fail) | 100/71/71 (fail) |
| 13 | `DataTies` | top | 33 | 6 | `SabPull` | 50/50/50 (fail) | 17/17/17 (fail) | 17/17/17 (fail) |
| 14 | `QkToAkU` | top | 35 | 1 | `LogRatioLowerBound` | 100/100/100 (PASS) | 0/0/0 (fail) | 0/0/0 (fail) |
| 15 | `SabPull` | top | 37 | 14 | `DataTies` | 71/29/29 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 16 | `IsCompletedStrictHens` | top | 42 | 8 | `ClassSumLemmas` | 0/0/0 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 17 | `ConstGen` | top | 45 | 10 | `LocalFactorSplitDv` | 60/80/60 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 18 | `SqSubLeNormSub` | top | 318 | 18 | `RowMulOfMirab` | 78/61/44 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 19 | `DualBasic` | top | 3093 | 2 | `GlobalSectionsRankAlgClosed` | 100/50/50 (fail) | 0/0/0 (fail) | 100/50/50 (fail) |
| 20 | `Statement` | top | 3375 | 30 | `WeightedMeanData` | 40/60/40 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 21 | `LocBasic` | mid | 3395 | 16 | `SchurIrreducible` | 81/75/56 (fail) | 50/50/44 (fail) | 0/0/0 (fail) |
| 22 | `SatBasic` | mid | 3495 | 3 | `KpqSubgroupCompact` | 100/67/67 (fail) | 33/0/0 (fail) | 67/33/33 (fail) |
| 23 | `ClassSumLemmas` | mid | 3514 | 12 | `IsCompletedStrictHens` | 100/83/83 (fail) | 75/75/75 (fail) | 0/0/0 (fail) |
| 24 | `LogRatioLowerBound` | mid | 6976 | 6 | `QkToAkU` | 0/0/0 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 25 | `HeightBoundExactNorms` | mid | 7370 | 22 | `SumNormSqLeHilbertSchmidt` | 18/45/18 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 26 | `FourierTransformKernelSurjective` | mid | 12777 | 32 | `ProdFormula` | 19/25/19 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 27 | `NeighbourConstruct` | mid | 12873 | 4 | `UniformisationConclusion` | 25/25/25 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 28 | `CharIdem` | mid | 13255 | 3 | `OneMemOfMulMemOfForallPrimeNotDvdStatement` | 0/0/0 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 29 | `IdxChange` | mid | 19852 | 44 | `CovolGram` | 86/18/18 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 30 | `ProdFormula` | mid | 21558 | 3 | `FourierTransformKernelSurjective` | 100/0/0 (fail) | 0/0/0 (fail) | 33/0/0 (fail) |
| 31 | `DegQuot` | mid | 27153 | 4 | `PushInvertible` | 100/25/25 (fail) | 50/0/0 (fail) | 25/0/0 (fail) |
| 32 | `CovolGram` | mid | 27893 | 1 | `IdxChange` | 100/0/0 (fail) | 100/0/0 (fail) | 0/0/0 (fail) |
| 33 | `PiSumForallInsertOnly` | mid | 38220 | 19 | `Statement` | 26/16/16 (fail) | 5/0/0 (fail) | 0/0/0 (fail) |
| 34 | `ShortVector` | mid | 39504 | 3 | `IsHolPeriods` | 0/0/0 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 35 | `StatementNorm` | mid | 39676 | 5 | `IsAbelianScheme` | 20/60/20 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 36 | `HermitianTensorMulHermitian` | low | 40708 | 3 | `DivIntoDualShift` | 100/67/67 (fail) | 100/33/33 (fail) | 100/33/33 (fail) |
| 37 | `DivIntoDualShift` | low | 40873 | 17 | `HermitianTensorMulHermitian` | 6/65/6 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 38 | `SumNormSqLeHilbertSchmidt` | low | 41748 | 15 | `HeightBoundExactNorms` | 40/0/0 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 39 | `MemVirtualCharactersIffSubCharacters` | low | 53658 | 1 | `SLeOfBlock` | 100/0/0 (fail) | 100/0/0 (fail) | 100/0/0 (fail) |
| 40 | `WeightedMeanData` | low | 55501 | 24 | `Statement` | 0/0/0 (fail) | 4/4/4 (fail) | 17/8/8 (fail) |
| 41 | `LocalFactorSplitDv` | low | 56130 | 6 | `ConstGen` | 33/50/33 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 42 | `Mirabolic` | low | 69151 | 17 | `MatrixMeasurableSpace` | 88/35/35 (fail) | 41/12/12 (fail) | 41/6/6 (fail) |
| 43 | `OrthSum` | low | 69920 | 6 | `SecBaseChangeAnySt` | 83/33/33 (fail) | 33/0/0 (fail) | 33/0/0 (fail) |
| 44 | `RowMulOfMirab` | low | 74088 | 25 | `SqSubLeNormSub` | 32/16/16 (fail) | 8/8/4 (fail) | 52/16/16 (fail) |
| 45 | `CharacterEqInducedOfImprimitivitySystem` | low | 75952 | 1 | `PrimeLogOverPWork` | 100/0/0 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 46 | `Assembly` | low | 121687 | 7 | `ThetaUnifAV` | 14/14/14 (fail) | 14/14/14 (fail) | 0/0/0 (fail) |
| 47 | `CovolumeDual` | low | 121688 | 3 | `IsGrpPullback` | 100/33/33 (fail) | 0/0/0 (fail) | 0/0/0 (fail) |
| 48 | `PrimeLogOverPWork` | low | 123660 | 12 | `CharacterEqInducedOfImprimitivitySystem` | 83/8/8 (fail) | 50/0/0 (fail) | 0/0/0 (fail) |
| 49 | `SLeOfBlock` | low | 123661 | 35 | `MemVirtualCharactersIffSubCharacters` | 100/63/63 (fail) | 17/17/17 (fail) | 0/0/0 (fail) |
| 50 | `OneMemOfMulMemOfForallPrimeNotDvdStatement` | low | 150823 | 1 | `CharIdem` | 100/100/100 (PASS) | 100/100/100 (PASS) | 100/100/100 (PASS) |
