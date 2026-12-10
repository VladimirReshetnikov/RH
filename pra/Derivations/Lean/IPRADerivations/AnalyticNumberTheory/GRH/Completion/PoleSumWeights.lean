import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumGerm

/-!
# The weights of the pole sum of a root list: the list and its bound

Notation of `PoleSumAlgebra`: `poleWeight a r0 p = a·(1/(r0 − p))·(1/(r1 − p))`, `r1 = chartOne r0`
(in the plane coordinate `p_s = p − r0`: `−a/(p_s·(1 − p_s))`); `weightsFrom W R a r0 N` says
`W_i ≐ poleWeight a r0 R_i` for `i < N`. `PoleSumGerm.weightsBounded W N M` says `|W_i| ≤ M`.

* `weightList a r0 R`: the list of the weights of the entries of `R`;
  `weight_list_from`: `weightsFrom (weightList a r0 R) R a r0 (length R)`, with no hypothesis. So
  the hypotheses `hWu`, `hWt` of `PoleSumAlgebra.regular_eq_reference` hold for
  `Wu = weightList (1/f) r0 Ru`, `Wt = weightList (−1/f) r0 Rt`;
* `pole_weight_bound`: if `|a| ≤ A`, `|r0 − p| ≥ e/F`, `|r1 − p| ≥ e/F` and `A·F² ≤ M·e²`, then
  `|poleWeight a r0 p| ≤ M`: the weight `1/(f·p_s(1 − p_s))` is bounded by `|1/f|·(F/e)²` when the
  root is at distance at least `e/F` from `s = 0` and from `s = 1`;
* `weights_bounded_of_apart`: hence `weightsBounded W N M` for the weights of a list all of whose
  entries are at distance at least `e/F` from `r0` and from `r1`.

Not proved here: the separations of the roots from `s = 0` and `s = 1` (`far0`, `far1`), the bound
`|a| ≤ A` of the scalar (`a = ±1/f`) and `A·F² ≤ M·e²` are hypotheses. No bound of the constants `K`
and `q0 = G(0)` is derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumWeights

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode
  subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalLowerBounds (lower subst_lower inverse_bound)
open GaussianRationalMetric (bounded qsub subst_bounded)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product)
open WeightedContourTables (chartOne subst_chartOne)
open TubeMarksNodes (factorsApart subst_factorsApart factor_at)
open PoleSumAlgebra (poleWeight subst_poleWeight weightsFrom subst_weightsFrom weights_at)
open PoleSumGerm (weightsBounded subst_weightsBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The list of the weights -/

/-- The weight of the entry `var 0` of the list, at the datum `var 1 = ((a, r0), R)`. -/
def weightListBody : PTm 2 :=
  poleWeight (fstT (fstT (var 1))) (sndT (fstT (var 1))) (entry (sndT (var 1)) (var 0))

/-- The list of the weights `poleWeight a r0 R_i`, `i < length R`. -/
def weightList (a r0 R : PTm n) : PTm n :=
  sequence weightListBody (length R) (pairT (pairT a r0) R)

ipra_subst weightList [subst_sequence, subst_length]

theorem weight_list_body_at (a r0 R i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightListBody i (pairT (pairT a r0) R) ≐ poleWeight a r0 (entry R i) := by
  simp only [weightListBody, inst2, subst_poleWeight, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (poleWeight (var 0) (var 1) (entry (var 2) (var 3)) : PTm 4)
    with [(congrFst (fst_pair (pairT a r0) R)).eqTrans (fst_pair a r0),
      (congrSnd (fst_pair (pairT a r0) R)).eqTrans (snd_pair a r0), snd_pair (pairT a r0) R, .eqRefl i]

/-- **The list of the weights has the weights.** -/
theorem weight_list_from (a r0 R : PTm n) :
    Γ ⊢[PRAAx] weightsFrom (weightList a r0 R) R a r0 (length R) := by
  unfold weightsFrom
  ipra_enter [hi] using [subst_weightList, subst_length]
  exact (sequence_decode weightListBody hi).eqTrans (weight_list_body_at _ _ _ (var 0))

/-! ### The bound of the weights -/

/-- **The bound of one weight**: `|a·(1/(r0 − p))·(1/(r1 − p))| ≤ M` if `|a| ≤ A`, the pole is at
distance at least `e/F` from `r0` and from `r1`, and `A·F² ≤ M·e²`. -/
theorem pole_weight_bound (a r0 p e F A M : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (ha : Γ ⊢[PRAAx] bounded a A one)
    (far0 : Γ ⊢[PRAAx] lower (qsub r0 p) e F) (far1 : Γ ⊢[PRAAx] lower (qsub (chartOne r0) p) e F)
    (hM : Γ ⊢[PRAAx] le (A*(F*F)) (M*(e*e))) : Γ ⊢[PRAAx] bounded (poleWeight a r0 p) M one :=
  let hee : Γ ⊢[PRAAx] le one (e*e) := positive_product _ _ he he
  bounded_radius_mono _ (A*(F*F)) (one*(e*e)) M one (positive_product _ _ (le_refl one) hee)
    (le_refl one) (le_congr (by ipra_ring) (by ipra_ring) hM)
    (bounded_product a _ A one (F*F) (e*e) (le_refl one) hee ha
      (bounded_product _ _ F e F e he he (inverse_bound _ e F he hF far0)
        (inverse_bound _ e F he hF far1)))

/-- **The bound of the weights of a root list**, all of whose entries are at distance at least
`e/F` from `r0` (`s = 0`) and from `r1` (`s = 1`). -/
theorem weights_bounded_of_apart (W R a r0 N e F A M : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le N (length R))
    (hW : Γ ⊢[PRAAx] weightsFrom W R a r0 N) (ha : Γ ⊢[PRAAx] bounded a A one)
    (far0 : Γ ⊢[PRAAx] factorsApart R r0 e F)
    (far1 : Γ ⊢[PRAAx] factorsApart R (chartOne r0) e F)
    (hM : Γ ⊢[PRAAx] le (A*(F*F)) (M*(e*e))) : Γ ⊢[PRAAx] weightsBounded W N M := by
  unfold weightsBounded
  ipra_enter [hi] with [he, hF, hN, hW, ha, far0, far1, hM]
  have hl := le_trans hi hN
  exact bound_congr (weights_at _ _ _ _ _ (var 0) hW hi).eqSymm (.eqRefl _) (.eqRefl _)
    (pole_weight_bound _ _ _ _ _ _ _ he hF ha (factor_at _ _ _ _ (var 0) far0 hl)
      (factor_at _ _ _ _ (var 0) far1 hl) hM)

#print axioms weight_list_from
#print axioms pole_weight_bound
#print axioms weights_bounded_of_apart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumWeights
