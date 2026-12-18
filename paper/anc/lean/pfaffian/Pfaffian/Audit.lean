import Pfaffian

/-! Axiom audit: every main theorem must depend only on `propext`, `Classical.choice`,
`Quot.sound`. -/

open Pfaffian Pfaffian.Instance

-- Section 2
#print axioms Pfaffian.d_eq_dSel
#print axioms Pfaffian.d_eq_ordered
#print axioms Pfaffian.isPfaffian_iff_exists
#print axioms Pfaffian.d_signCols
#print axioms Pfaffian.isPfaffian_signCols_both
-- Proposition 3 and equation (1)
#print axioms Pfaffian.consistent_iff_notMem_span
#print axioms Pfaffian.exists_small_inconsistent
#print axioms Pfaffian.eq_one
#print axioms Pfaffian.isSignable_iff_solvable
#print axioms Pfaffian.finrank_evenSubspace
#print axioms Pfaffian.not_isSignable_iff_certificate
#print axioms Pfaffian.signable_of_card_le_three
-- Section 3 construction and Section 4
#print axioms Pfaffian.Instance.exists_sel_of_isCommonBasis
#print axioms Pfaffian.Instance.d_Tsel
#print axioms Pfaffian.Instance.det_tree
#print axioms Pfaffian.Instance.lemma4
#print axioms Pfaffian.Instance.lemma4_commonBasis
#print axioms Pfaffian.Instance.linkage_of_negative
#print axioms Pfaffian.Instance.negative_of_linkage
#print axioms Pfaffian.Instance.lemma5
#print axioms Pfaffian.Instance.det_baseline
#print axioms Pfaffian.Instance.four_common_bases_explicit
#print axioms Pfaffian.Instance.four_common_bases
-- Theorem 1
#print axioms Pfaffian.Instance.theorem1_pfaffian
#print axioms Pfaffian.Instance.theorem1_signable
#print axioms Pfaffian.Instance.signable_iff_pfaffian
#print axioms Pfaffian.Instance.theorem1_size
-- Total unimodularity
#print axioms Pfaffian.IsIncidenceLike.isTotallyUnimodular
#print axioms Pfaffian.Instance.A_isTotallyUnimodular
#print axioms Pfaffian.Instance.P_isTotallyUnimodular
-- Sanity examples
#print axioms Pfaffian.intro_not_pfaffian
#print axioms Pfaffian.intro_signable
#print axioms Pfaffian.routes_hasLinkage
#print axioms Pfaffian.bottleneck_not_hasLinkage
-- Section 5 / Theorem 2
#print axioms Pfaffian.Instance.N_eq
#print axioms Pfaffian.Instance.det_B
#print axioms Pfaffian.Instance.N_support
#print axioms Pfaffian.Instance.N_entries
#print axioms Pfaffian.Instance.N_diag
#print axioms Pfaffian.Instance.eq_two
#print axioms Pfaffian.Instance.theorem2
#print axioms Pfaffian.isP0_of_good
#print axioms Pfaffian.isP0_of_two_nonzeros
-- Proposition 9
#print axioms Pfaffian.searchLoop_invariant
#print axioms Pfaffian.searchLoop_correct
#print axioms Pfaffian.findSigning_correct
#print axioms Pfaffian.Correct.isSignable_iff
#print axioms Pfaffian.recover_spec
-- Expansion property and Corollary 8
#print axioms Pfaffian.Instance.card_scope
#print axioms Pfaffian.Instance.expansion
#print axioms Pfaffian.Instance.corollary6
-- Digraph bridge and total unimodularity of N
#print axioms Pfaffian.DegreeNormalDigraph.adj_toInstance
#print axioms Pfaffian.DegreeNormalDigraph.theorem1
#print axioms Pfaffian.Instance.N_isTotallyUnimodular
-- Matroid corollary (conditional on the named hypothesis `TURepUnique`)
#print axioms Pfaffian.webbPfaffian_iff_isSignable
#print axioms Pfaffian.Instance.webb_corollary
-- Section 5 sanity
#print axioms Pfaffian.routes_loopless
-- Remarks in Sections 5 and 6
#print axioms Pfaffian.d_compSel
#print axioms Pfaffian.isP0_iff_sign_constancy
#print axioms Pfaffian.Instance.det_Mdel
#print axioms Pfaffian.Instance.det_reorder
-- Packaged main theorems
#print axioms Pfaffian.theorem1
#print axioms Pfaffian.theorem2
#print axioms Pfaffian.theorem2_two
#print axioms Pfaffian.det_mem_of_goodP
#print axioms Pfaffian.principal_minor_zero_or_pow_two
