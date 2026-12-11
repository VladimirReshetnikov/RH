import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelAlgebra

/-!
# The reduced weights of a root list: the list and its bound

Notation of `ZeroFreeModelAlgebra`: `reducedWeight a r0 p = a·(1/(r1 − p))`, `r1 = chartOne r0` (in
the plane coordinate `p_s = p − r0`: `a/(1 − p_s)`); `reducedFrom W R a r0 N` says
`W_i ≐ reducedWeight a r0 R_i` for `i < N`. `PoleSumGerm.weightsBounded W N M` says `|W_i| ≤ M`.

* `reducedList a r0 R`: the list of the reduced weights of the entries of `R`;
  `reduced_list_from`: `reducedFrom (reducedList a r0 R) R a r0 (length R)`, with no hypothesis. So
  the hypotheses `hWu`, `hWt` of `ZeroFreeModelAlgebra.zero_free_eq_reference` hold for
  `Wu = reducedList (−1/f) r0 Ru`, `Wt = reducedList (1/f) r0 Rt`;
* `reduced_weight_bound`: if `|a| ≤ A`, `|r1 − p| ≥ e/F` and `A·F ≤ M·e`, then
  `|reducedWeight a r0 p| ≤ M`;
* `reduced_weights_bounded`: hence `weightsBounded W N M` for the reduced weights of a list all of
  whose entries are at distance at least `e/F` from `r1` (`s = 1`).

Against `PoleSumWeights.weights_bounded_of_apart`: the separation `far0` of the roots from `r0`
(`s = 0`) is absent, and the bound is `A·F/e` in place of `A·(F/e)²`.

Not proved here: the separation of the roots from `s = 1` (`far1`), the bound `|a| ≤ A` of the
scalar (`a = ±1/f`) and `A·F ≤ M·e` are hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelWeights

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower inverse_bound)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product)
open WeightedContourTables (chartOne)
open TubeMarksNodes (factorsApart factor_at)
open PoleSumGerm (weightsBounded)
open ZeroFreeModelAlgebra (reducedWeight subst_reducedWeight reducedFrom reduced_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The list of the reduced weights -/

/-- The reduced weight of the entry `var 0` of the list, at the datum `var 1 = ((a, r0), R)`. -/
def reducedListBody : PTm 2 :=
  reducedWeight (fstT (fstT (var 1))) (sndT (fstT (var 1))) (entry (sndT (var 1)) (var 0))

/-- The list of the weights `reducedWeight a r0 R_i`, `i < length R`. -/
def reducedList (a r0 R : PTm n) : PTm n :=
  sequence reducedListBody (length R) (pairT (pairT a r0) R)

ipra_subst reducedList

theorem reduced_list_body_at (a r0 R i : PTm n) :
    Γ ⊢[PRAAx] inst2 reducedListBody i (pairT (pairT a r0) R) ≐ reducedWeight a r0 (entry R i) := by
  simp only [reducedListBody, inst2, subst_reducedWeight, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (reducedWeight (var 0) (var 1) (entry (var 2) (var 3)) : PTm 4)
    with [(congrFst (fst_pair (pairT a r0) R)).eqTrans (fst_pair a r0),
      (congrSnd (fst_pair (pairT a r0) R)).eqTrans (snd_pair a r0), snd_pair (pairT a r0) R, .eqRefl i]

/-- **The list of the reduced weights has the reduced weights.** -/
theorem reduced_list_from (a r0 R : PTm n) :
    Γ ⊢[PRAAx] reducedFrom (reducedList a r0 R) R a r0 (length R) := by
  unfold reducedFrom
  ipra_enter [hi]
  exact (sequence_decode reducedListBody hi).eqTrans (reduced_list_body_at _ _ _ (var 0))

/-! ### The bound of the reduced weights -/

/-- **The bound of one reduced weight**: `|a·(1/(r1 − p))| ≤ M` if `|a| ≤ A`, the pole is at
distance at least `e/F` from `r1`, and `A·F ≤ M·e`. -/
theorem reduced_weight_bound (a r0 p e F A M : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (ha : Γ ⊢[PRAAx] bounded a A one)
    (far1 : Γ ⊢[PRAAx] lower (qsub (chartOne r0) p) e F)
    (hM : Γ ⊢[PRAAx] le (A*F) (M*e)) : Γ ⊢[PRAAx] bounded (reducedWeight a r0 p) M one :=
  bounded_radius_mono _ (A*F) (one*e) M one (positive_product _ _ (le_refl one) he)
    (le_refl one) (le_congr (by ipra_ring) (by ipra_ring) hM)
    (bounded_product a _ A one F e (le_refl one) he ha (inverse_bound _ e F he hF far1))

/-- **The bound of the reduced weights of a root list**, all of whose entries are at distance at
least `e/F` from `r1` (`s = 1`). -/
theorem reduced_weights_bounded (W R a r0 N e F A M : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R))
    (hW : Γ ⊢[PRAAx] reducedFrom W R a r0 N) (ha : Γ ⊢[PRAAx] bounded a A one)
    (far1 : Γ ⊢[PRAAx] factorsApart R (chartOne r0) e F)
    (hM : Γ ⊢[PRAAx] le (A*F) (M*e)) : Γ ⊢[PRAAx] weightsBounded W N M := by
  unfold weightsBounded
  ipra_enter [hi] with [he, hF, hN, hW, ha, far1, hM]
  have hl := le_trans hi hN
  exact bound_congr (reduced_at _ _ _ _ _ (var 0) hW hi).eqSymm (.eqRefl _) (.eqRefl _)
    (reduced_weight_bound _ _ _ _ _ _ _ he hF ha (factor_at _ _ _ _ (var 0) far1 hl) hM)

#print axioms reduced_list_from
#print axioms reduced_weight_bound
#print axioms reduced_weights_bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ZeroFreeModelWeights
