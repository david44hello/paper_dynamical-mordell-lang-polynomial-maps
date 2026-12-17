# Kernel axiom audit

Lean reported dependencies for 40 distinct declarations in 31 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 19.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `DMLPoly.eq_14` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.eq_18_growth` | 35 | `propext` |
| `DMLPoly.eq_24` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.eq_25` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.eq_25_first` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.eq_7` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.lemma_2_1_consequences` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.lemma_2_1_cycle_abs` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.lemma_2_1_primitive_root_period` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.lemma_2_1_zero_not_periodic` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.lemma_2_2_nondense` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.lemma_2_2_tail_closures` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.lemma_4_1` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.lemma_4_2` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec1_1_invariant_line` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec1_1_powering_fixed_count` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec1_dim_one` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec1_dim_one_DML` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec1_exceptional_set` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec1_finite_orbit` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec1_iterates_distinct` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec3_2_order_of_forms` | 29, 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec4_4_assembly` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec4_4_local_return` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec5_1_power_fixed_points` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec5_2_Mstar_dvd_iff` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec5_2_Mstar_period` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec5_2_choice_of_roots` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec5_2_period_order` | 42 | `Quot.sound`, `propext` |
| `DMLPoly.sec5_2_ratio_period` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec5_2_ratio_period_general` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec5_2_small_cases` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec5_2_tuple_connectivity` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec5_3_count_exceeds` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec5_4_dense_progressions` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.sec5_4_final_step` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.thmA_DML_of_thmA` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.thmA_dim_one` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.thmA_in_particular` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `DMLPoly.thmA_of_alg_indep` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
