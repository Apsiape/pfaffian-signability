# Pfaffian testing and signability for matrix pairs are coNP-complete

Nidhal Mghirbi and Seth Douglas

## Reading the checked proof

For the main reductions start at [Main.lean](pfaffian/Pfaffian/Main.lean). For a normalized linkage instance, `theorem1` proves that a linkage exists precisely when the constructed pair fails the Pfaffian property and precisely when it fails signability. The statement also records total unimodularity, dimensions and the two identity blocks. With looplessness, `theorem2` proves the network formula, unit diagonal, sparsity, total unimodularity and equivalence with failure of the principal-minor test.

[FourIsSharp.lean](FourIsSharp.lean) defines an obstruction by quantifying over all column signings. For a nonsignable pair from this construction over the rationals it proves existence of an obstruction of size four and rules out every smaller obstruction. The statement is specific to the construction. General nonsignable rational pairs can have a two-basis obstruction.

## How far the formal argument goes

Proposition 3 is formalized over arbitrary fields. The sign equations and the signing oracle have their own field hypotheses. The oracle result is a correctness theorem under specifications of the oracles. The sparse case uses contraction in Lean and a cycle expansion on paper. For unit diagonal with one possible off-diagonal entry per column, the predicate `Good` in `TwoNonzeros.lean` includes the absolute-value bound used in the text.

The code for Corollary 7 assumes `TURepUnique`. Its proof by comparing the two normalized representations on chordless cycles is in Section 4.1. The main matrix theorems do not require this assumption. The preliminary reduction of high outdegrees, linkage hardness, bit complexity, and complexity-class conclusions remain outside the formalization. Some identifiers predate the present numbering. In particular `Instance.corollary6` corresponds to Corollary 8.

## From the paper to Lean

The links lead to declaration lines in the supplied sources. The table identifies the relevant mathematics. Individual declarations can prove a component of a paper statement or use a different formulation. The precise quantified statement and any hypotheses are in the linked file.

| Paper | Entry points |
| --- | --- |
| §§1–2 · conventions and examples | [`d_eq_ordered`](pfaffian/Pfaffian/Basic.lean#L195), [`d_signCols`](pfaffian/Pfaffian/Basic.lean#L116), [`intro_not_pfaffian`](pfaffian/Pfaffian/Examples.lean#L46), [`intro_signable`](pfaffian/Pfaffian/Examples.lean#L57) |
| Proposition 3 · inconsistency over a field | [`eq_one`](pfaffian/Pfaffian/Certificate.lean#L117), [`finrank_evenSubspace`](pfaffian/Pfaffian/Certificate.lean#L185), [`not_isSignable_iff_certificate`](pfaffian/Pfaffian/Certificate.lean#L201) |
| §3 · normalized digraph | [`adj_toInstance`](pfaffian/Pfaffian/Digraph.lean#L86), [`theorem1`](pfaffian/Pfaffian/Digraph.lean#L114) |
| Lemma 4 · tree signs | [`det_tree`](pfaffian/Pfaffian/Lemma4.lean#L69), [`lemma4_commonBasis`](pfaffian/Pfaffian/Theorem1.lean#L41) |
| Lemma 5 · both directions | [`linkage_of_negative`](pfaffian/Pfaffian/Lemma5.lean#L206), [`negative_of_linkage`](pfaffian/Pfaffian/LinkageTree.lean#L215), [`lemma5`](pfaffian/Pfaffian/LinkageTree.lean#L221) |
| Proposition 6 · four is sharp | [`four_common_bases_explicit`](pfaffian/Pfaffian/FourBases.lean#L142), [`signable_of_card_le_three`](pfaffian/Pfaffian/Certificate.lean#L325), [`four_is_sharp`](FourIsSharp.lean#L18) |
| Theorem 1 · matrix reduction | [`theorem1`](pfaffian/Pfaffian/Main.lean#L24), [`signable_iff_pfaffian`](pfaffian/Pfaffian/Theorem1.lean#L94) |
| Corollary 7 · representation hypothesis | [`webbPfaffian_iff_isSignable`](pfaffian/Pfaffian/WebbCorollary.lean#L97), [`webb_corollary`](pfaffian/Pfaffian/WebbCorollary.lean#L131) |
| §5 · principal minor identity | [`eq_two`](pfaffian/Pfaffian/Network.lean#L243), [`isP0_iff_sign_constancy`](pfaffian/Pfaffian/Complementary.lean#L103) |
| Theorem 2 · network reduction | [`N_isTotallyUnimodular`](pfaffian/Pfaffian/NetworkTU.lean#L23), [`theorem2`](pfaffian/Pfaffian/Main.lean#L38) |
| Theorem 2 · two entries | [`isP0_of_good`](pfaffian/Pfaffian/TwoNonzeros.lean#L243), [`theorem2_two`](pfaffian/Pfaffian/Main.lean#L48), [`principal_minor_zero_or_pow_two`](pfaffian/Pfaffian/TwoNonzeros.lean#L285) |
| §6 · examples and expansion | [`routes_hasLinkage`](pfaffian/Pfaffian/Examples.lean#L89), [`bottleneck_not_hasLinkage`](pfaffian/Pfaffian/Examples.lean#L132), [`expansion`](pfaffian/Pfaffian/Corollary6.lean#L59), [`corollary6`](pfaffian/Pfaffian/Corollary6.lean#L248) |
| Proposition 9 · signing and witness recovery | [`searchLoop_invariant`](pfaffian/Pfaffian/Oracle.lean#L104), [`findSigning_correct`](pfaffian/Pfaffian/Oracle.lean#L223), [`isSignable_iff`](pfaffian/Pfaffian/Oracle.lean#L243), [`recover_spec`](pfaffian/Pfaffian/Oracle.lean#L259) |

## Complete list of individually audited declarations

The verifier also replays the modules containing the helper lemmas and checks the dependencies of the exported targets. A declaration can depend on other targets in this list. Counts refer to named checks and do not measure independent results or coverage of the printed pages.

| No. | Fully qualified name | Source |
| ---: | --- | --- |
| 1 | `Pfaffian.d_eq_dSel` | [Basic.lean · 55](pfaffian/Pfaffian/Basic.lean#L55) |
| 2 | `Pfaffian.d_eq_ordered` | [Basic.lean · 195](pfaffian/Pfaffian/Basic.lean#L195) |
| 3 | `Pfaffian.isPfaffian_iff_exists` | [Basic.lean · 84](pfaffian/Pfaffian/Basic.lean#L84) |
| 4 | `Pfaffian.d_signCols` | [Basic.lean · 116](pfaffian/Pfaffian/Basic.lean#L116) |
| 5 | `Pfaffian.isPfaffian_signCols_both` | [Basic.lean · 176](pfaffian/Pfaffian/Basic.lean#L176) |
| 6 | `Pfaffian.consistent_iff_notMem_span` | [LinearSystem.lean · 38](pfaffian/Pfaffian/LinearSystem.lean#L38) |
| 7 | `Pfaffian.exists_small_inconsistent` | [LinearSystem.lean · 79](pfaffian/Pfaffian/LinearSystem.lean#L79) |
| 8 | `Pfaffian.eq_one` | [Certificate.lean · 117](pfaffian/Pfaffian/Certificate.lean#L117) |
| 9 | `Pfaffian.isSignable_iff_solvable` | [Certificate.lean · 159](pfaffian/Pfaffian/Certificate.lean#L159) |
| 10 | `Pfaffian.finrank_evenSubspace` | [Certificate.lean · 185](pfaffian/Pfaffian/Certificate.lean#L185) |
| 11 | `Pfaffian.not_isSignable_iff_certificate` | [Certificate.lean · 201](pfaffian/Pfaffian/Certificate.lean#L201) |
| 12 | `Pfaffian.signable_of_card_le_three` | [Certificate.lean · 325](pfaffian/Pfaffian/Certificate.lean#L325) |
| 13 | `Pfaffian.Instance.exists_sel_of_isCommonBasis` | [Construction.lean · 149](pfaffian/Pfaffian/Construction.lean#L149) |
| 14 | `Pfaffian.Instance.d_Tsel` | [Construction.lean · 138](pfaffian/Pfaffian/Construction.lean#L138) |
| 15 | `Pfaffian.Instance.det_tree` | [Lemma4.lean · 69](pfaffian/Pfaffian/Lemma4.lean#L69) |
| 16 | `Pfaffian.Instance.lemma4` | [Lemma4.lean · 194](pfaffian/Pfaffian/Lemma4.lean#L194) |
| 17 | `Pfaffian.Instance.lemma4_commonBasis` | [Theorem1.lean · 41](pfaffian/Pfaffian/Theorem1.lean#L41) |
| 18 | `Pfaffian.Instance.linkage_of_negative` | [Lemma5.lean · 206](pfaffian/Pfaffian/Lemma5.lean#L206) |
| 19 | `Pfaffian.Instance.negative_of_linkage` | [LinkageTree.lean · 215](pfaffian/Pfaffian/LinkageTree.lean#L215) |
| 20 | `Pfaffian.Instance.lemma5` | [LinkageTree.lean · 221](pfaffian/Pfaffian/LinkageTree.lean#L221) |
| 21 | `Pfaffian.Instance.det_baseline` | [FourBases.lean · 58](pfaffian/Pfaffian/FourBases.lean#L58) |
| 22 | `Pfaffian.Instance.four_common_bases_explicit` | [FourBases.lean · 142](pfaffian/Pfaffian/FourBases.lean#L142) |
| 23 | `Pfaffian.Instance.four_common_bases` | [FourBases.lean · 233](pfaffian/Pfaffian/FourBases.lean#L233) |
| 24 | `Pfaffian.Instance.theorem1_pfaffian` | [Theorem1.lean · 67](pfaffian/Pfaffian/Theorem1.lean#L67) |
| 25 | `Pfaffian.Instance.theorem1_signable` | [Theorem1.lean · 82](pfaffian/Pfaffian/Theorem1.lean#L82) |
| 26 | `Pfaffian.Instance.signable_iff_pfaffian` | [Theorem1.lean · 94](pfaffian/Pfaffian/Theorem1.lean#L94) |
| 27 | `Pfaffian.Instance.theorem1_size` | [Theorem1.lean · 100](pfaffian/Pfaffian/Theorem1.lean#L100) |
| 28 | `Pfaffian.IsIncidenceLike.isTotallyUnimodular` | [TU.lean · 128](pfaffian/Pfaffian/TU.lean#L128) |
| 29 | `Pfaffian.Instance.A_isTotallyUnimodular` | [TU.lean · 144](pfaffian/Pfaffian/TU.lean#L144) |
| 30 | `Pfaffian.Instance.P_isTotallyUnimodular` | [TU.lean · 147](pfaffian/Pfaffian/TU.lean#L147) |
| 31 | `Pfaffian.intro_not_pfaffian` | [Examples.lean · 46](pfaffian/Pfaffian/Examples.lean#L46) |
| 32 | `Pfaffian.intro_signable` | [Examples.lean · 57](pfaffian/Pfaffian/Examples.lean#L57) |
| 33 | `Pfaffian.routes_hasLinkage` | [Examples.lean · 89](pfaffian/Pfaffian/Examples.lean#L89) |
| 34 | `Pfaffian.bottleneck_not_hasLinkage` | [Examples.lean · 132](pfaffian/Pfaffian/Examples.lean#L132) |
| 35 | `Pfaffian.Instance.N_eq` | [Network.lean · 91](pfaffian/Pfaffian/Network.lean#L91) |
| 36 | `Pfaffian.Instance.det_B` | [Network.lean · 38](pfaffian/Pfaffian/Network.lean#L38) |
| 37 | `Pfaffian.Instance.N_support` | [Network.lean · 160](pfaffian/Pfaffian/Network.lean#L160) |
| 38 | `Pfaffian.Instance.N_entries` | [Network.lean · 188](pfaffian/Pfaffian/Network.lean#L188) |
| 39 | `Pfaffian.Instance.N_diag` | [Network.lean · 198](pfaffian/Pfaffian/Network.lean#L198) |
| 40 | `Pfaffian.Instance.eq_two` | [Network.lean · 243](pfaffian/Pfaffian/Network.lean#L243) |
| 41 | `Pfaffian.Instance.theorem2` | [Network.lean · 278](pfaffian/Pfaffian/Network.lean#L278) |
| 42 | `Pfaffian.isP0_of_good` | [TwoNonzeros.lean · 243](pfaffian/Pfaffian/TwoNonzeros.lean#L243) |
| 43 | `Pfaffian.isP0_of_two_nonzeros` | [TwoNonzeros.lean · 249](pfaffian/Pfaffian/TwoNonzeros.lean#L249) |
| 44 | `Pfaffian.searchLoop_invariant` | [Oracle.lean · 104](pfaffian/Pfaffian/Oracle.lean#L104) |
| 45 | `Pfaffian.searchLoop_correct` | [Oracle.lean · 201](pfaffian/Pfaffian/Oracle.lean#L201) |
| 46 | `Pfaffian.findSigning_correct` | [Oracle.lean · 223](pfaffian/Pfaffian/Oracle.lean#L223) |
| 47 | `Pfaffian.Correct.isSignable_iff` | [Oracle.lean · 243](pfaffian/Pfaffian/Oracle.lean#L243) |
| 48 | `Pfaffian.recover_spec` | [Oracle.lean · 259](pfaffian/Pfaffian/Oracle.lean#L259) |
| 49 | `Pfaffian.Instance.card_scope` | [Expansion.lean · 66](pfaffian/Pfaffian/Expansion.lean#L66) |
| 50 | `Pfaffian.Instance.expansion` | [Corollary6.lean · 59](pfaffian/Pfaffian/Corollary6.lean#L59) |
| 51 | `Pfaffian.Instance.corollary6` | [Corollary6.lean · 248](pfaffian/Pfaffian/Corollary6.lean#L248) |
| 52 | `Pfaffian.DegreeNormalDigraph.adj_toInstance` | [Digraph.lean · 86](pfaffian/Pfaffian/Digraph.lean#L86) |
| 53 | `Pfaffian.DegreeNormalDigraph.theorem1` | [Digraph.lean · 114](pfaffian/Pfaffian/Digraph.lean#L114) |
| 54 | `Pfaffian.Instance.N_isTotallyUnimodular` | [NetworkTU.lean · 23](pfaffian/Pfaffian/NetworkTU.lean#L23) |
| 55 | `Pfaffian.webbPfaffian_iff_isSignable` | [WebbCorollary.lean · 97](pfaffian/Pfaffian/WebbCorollary.lean#L97) |
| 56 | `Pfaffian.Instance.webb_corollary` | [WebbCorollary.lean · 131](pfaffian/Pfaffian/WebbCorollary.lean#L131) |
| 57 | `Pfaffian.routes_loopless` | [Examples2.lean · 18](pfaffian/Pfaffian/Examples2.lean#L18) |
| 58 | `Pfaffian.d_compSel` | [Complementary.lean · 33](pfaffian/Pfaffian/Complementary.lean#L33) |
| 59 | `Pfaffian.isP0_iff_sign_constancy` | [Complementary.lean · 103](pfaffian/Pfaffian/Complementary.lean#L103) |
| 60 | `Pfaffian.Instance.det_Mdel` | [DeletedVertex.lean · 47](pfaffian/Pfaffian/DeletedVertex.lean#L47) |
| 61 | `Pfaffian.Instance.det_reorder` | [DeletedVertex.lean · 60](pfaffian/Pfaffian/DeletedVertex.lean#L60) |
| 62 | `Pfaffian.theorem1` | [Main.lean · 24](pfaffian/Pfaffian/Main.lean#L24) |
| 63 | `Pfaffian.theorem2` | [Main.lean · 38](pfaffian/Pfaffian/Main.lean#L38) |
| 64 | `Pfaffian.theorem2_two` | [Main.lean · 48](pfaffian/Pfaffian/Main.lean#L48) |
| 65 | `Pfaffian.det_mem_of_goodP` | [TwoNonzeros.lean · 70](pfaffian/Pfaffian/TwoNonzeros.lean#L70) |
| 66 | `Pfaffian.principal_minor_zero_or_pow_two` | [TwoNonzeros.lean · 285](pfaffian/Pfaffian/TwoNonzeros.lean#L285) |
| 67 | `Pfaffian.Instance.four_is_sharp` | [FourIsSharp.lean · 18](FourIsSharp.lean#L18) |
