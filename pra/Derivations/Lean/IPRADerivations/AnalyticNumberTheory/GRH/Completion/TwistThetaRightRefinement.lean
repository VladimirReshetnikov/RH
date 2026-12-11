import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCompactVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightNamedKernel
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! Common compact suffixes on the dilated and original right-endpoint meshes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightRefinement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerExponentCompactBounds (source subst_source)
open GaussianEulerWeightedHalfDecay (radius_rescale)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRiemannRefinement (cellDistances leftSum refinement weight)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaRightCompactVariation (integrand subst_integrand cellError cellErrorDenominator right_mesh_variation)
open TwistThetaRightNamedKernel (namedData subst_namedData)
open TwistThetaRightTimeKernel (kernelData)
open TwistThetaGaussianShiftIdentity (piBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def meshValue (i step V j p z r s B : PTm n) : PTm n :=
  integrand r p s B (step*succ i) V j z

ipra_subst meshValue [subst_integrand]

def meshData (step V j p z r s B : PTm n) : PTm n := namedData step V j p z r s B

ipra_subst meshData [subst_namedData]

def meshBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  let d := sndT c
  meshValue (var 0) (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (fstT (fstT d)) (sndT (fstT d)) (sndT d)

theorem mesh_at (i k V j p z r w B : PTm n) :
    Γ ⊢[PRAAx] inst2 meshBody i (namedData k V j p z r w B) ≐
      meshValue i k V j p z r w B := by
  let data := namedData k V j p z r w B
  let a := fstT data
  let b := fstT (sndT data)
  let c := sndT (sndT data)
  let d := sndT c
  have ha : Γ ⊢[PRAAx] a ≐ pairT k V := by
    unfold a data
    ipra_pair_simp using [namedData, kernelData]
  have hb : Γ ⊢[PRAAx] b ≐ pairT j p := by
    unfold b data
    ipra_pair_simp using [namedData, kernelData]
  have hc : Γ ⊢[PRAAx] c ≐ pairT z (pairT (pairT r w) B) := by
    unfold c data
    ipra_pair_simp using [namedData, kernelData]
  have hd : Γ ⊢[PRAAx] d ≐ pairT (pairT r w) B := (congrSndT hc).eqTrans (snd_pair _ _)
  have he := (congrFstT hd).eqTrans (fst_pair _ _)
  simp only [meshBody, inst2, subst_meshValue, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (meshValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
    with [Prf.eqRefl i, (congrFstT ha).eqTrans (fst_pair _ _),
      (congrSndT ha).eqTrans (snd_pair _ _), (congrFstT hb).eqTrans (fst_pair _ _),
      (congrSndT hb).eqTrans (snd_pair _ _), (congrFstT hc).eqTrans (fst_pair _ _),
      (congrFstT he).eqTrans (fst_pair _ _), (congrSndT he).eqTrans (snd_pair _ _),
      (congrSndT hd).eqTrans (snd_pair _ _)] using [subst_meshValue]

def suffix (step start H V j p z r s B : PTm n) : PTm n :=
  qmul (radiusPoint step V) (sum (offB meshBody) H (pairT start (meshData step V j p z r s B)))

private theorem offset_quo (i K L : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] quo (K*L+i) K ≐ L+quo i K :=
  (congrAp2 quoF (add_comm _ _) (.eqRefl K)).eqTrans
    ((Division.div_mod_add_mul (Common.pos_of_one_le hK)).andE₁.eqTrans (add_comm _ _))

private theorem coarse_step (K N V : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] weight (K*N) V N ≐ radiusPoint K V :=
  (fraction_is_radius_point _ _ (positive_product _ _ hV hN)).eqTrans (radius_rescale K V N hV hN)

private theorem fine_step (K N V : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] weight (K*N) V (K*N) ≐ radiusPoint one V :=
  (fraction_is_radius_point _ _ (positive_product _ _ hV (positive_product _ _ hK hN))).eqTrans
    ((radius_congr (one_mul (K*N)).eqSymm (.eqRefl _)).eqTrans
      (radius_rescale one V (K*N) hV (positive_product _ _ hK hN)))

/-- Refine a positive-time suffix with the actual right endpoints on both
meshes. All mesh values retain the original Gaussian and time-power clocks. -/
theorem right_suffix_refinement (K L N V j p q z r t s B R E T : PTm n)
    (hs : Γ ⊢[PRAAx] source s R B E) (hK : Γ ⊢[PRAAx] le one K)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T)
    (hj : Γ ⊢[PRAAx] le j one) (bottom : Γ ⊢[PRAAx] le V (E*succ (K*L)))
    (top : Γ ⊢[PRAAx] le (K*(L+N)) (T*V))
    (mesh : Γ ⊢[PRAAx] le (two*T*K*piBound z) V) :
    Γ ⊢[PRAAx] distanceBounded (suffix one (K*L) (K*N) V j q z t s B)
      (suffix K L N V j p z r s B)
      ((K*N)*cellError r t p q R E T (T*V) K V z) (V*cellErrorDenominator r t p q V) := by
  let f := offB meshBody
  let x := pairT (K*L) (meshData one V j q z t s B)
  let y := pairT L (meshData K V j p z r s B)
  let A := cellError r t p q R E T (T*V) K V z
  let D := cellErrorDenominator r t p q V
  have d : Γ ⊢[PRAAx] le one D := positive_product _ _
    (GaussianNamedInverseRate.denominator_positive V r t hV)
    (GaussianNamedSmallPerturbationTransport.denominator_positive p q (V*V) (positive_product _ _ hV hV))
  have entries : Γ ⊢[PRAAx] cellDistances f f N K x y A D := by
    unfold cellDistances
    ipra_enter [hi] with [hs, hK, hV, hT, hj, bottom, top, mesh, d]
      using [x, y, A, D, subst_meshData, subst_source, cellError, cellErrorDenominator,
        GaussianEulerCompactPowerVariation.subst_lipschitz,
        GaussianEulerCompactPowerMajorant.majorant, GaussianEulerCompactPowerMajorant.exponentRadius,
        GaussianCompactLogarithmBounds.subst_radius, GaussianNamedInverseRate.subst_rateNumerator,
        GaussianNamedInverseRate.subst_rateDenominator, TwistThetaGaussianParityVariation.subst_errorNumerator,
        GaussianNamedSmallPerturbationTransport.subst_budgetDenominator, GaussianNameBounds.subst_U]
    ipra_scope i sh Δ
    let k := sh K
    let l := sh L
    let v := sh V
    let I := k*l+i
    have inRange : Δ ⊢[PRAAx] lt I (k*(l+sh N)) :=
      le_congr (add_succ _ _) (mul_add _ _ _).eqSymm (add_le_add₂ (le_refl _) hi)
    have lo : Δ ⊢[PRAAx] le v (sh E*succ I) :=
      le_trans bottom (mul_le_mul_left _ (Common.succ_le_succ (le_add_right _ _)))
    have near := right_mesh_variation (sh r) (sh t) (sh p) (sh q) (sh s) (sh R) (sh B) (sh E) (sh T)
      I k (l+sh N) v (sh j) (sh z) hs hK hV hT hj inRange lo top mesh
    have right : Δ ⊢[PRAAx] meshValue (quo I k) k v (sh j) (sh p) (sh z) (sh r) (sh s) (sh B) ≐
        meshValue (l+quo i k) k v (sh j) (sh p) (sh z) (sh r) (sh s) (sh B) := by
      ipra_congr (meshValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
        with [offset_quo i k l hK, .eqRefl k, .eqRefl v, .eqRefl (sh j), .eqRefl (sh p), .eqRefl (sh z),
          .eqRefl (sh r), .eqRefl (sh s), .eqRefl (sh B)] using [subst_meshValue]
    have fine := (inst2_offB_pair (Γ := Δ) meshBody i (k*l)
      (meshData one v (sh j) (sh q) (sh z) (sh t) (sh s) (sh B))).eqTrans
      (mesh_at I one v (sh j) (sh q) (sh z) (sh t) (sh s) (sh B))
    have coarse := (inst2_offB_pair (Γ := Δ) meshBody (quo i k) l
      (meshData k v (sh j) (sh p) (sh z) (sh r) (sh s) (sh B))).eqTrans
      (mesh_at (l+quo i k) k v (sh j) (sh p) (sh z) (sh r) (sh s) (sh B))
    have fineValue : Δ ⊢[PRAAx] meshValue I one v (sh j) (sh q) (sh z) (sh t) (sh s) (sh B) ≐
        integrand (sh t) (sh q) (sh s) (sh B) (succ I) v (sh j) (sh z) := by
      unfold meshValue
      ipra_congr (integrand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))
        with [.eqRefl (sh t), .eqRefl (sh q), .eqRefl (sh s), .eqRefl (sh B),
          one_mul (succ I), .eqRefl v, .eqRefl (sh j), .eqRefl (sh z)] using [subst_integrand]
    exact distance_symmetric _ _ _ _ d
      (distance_congr (right.eqTrans coarse.eqSymm) (fine.eqTrans fineValue).eqSymm (.eqRefl _) (.eqRefl _) near)
  have compare := refinement f f N K x y (K*N) V A D hN hK hV d entries
  exact distance_congr (qmul_congr (fine_step K N V hK hN hV) (.eqRefl _))
    (qmul_congr (coarse_step K N V hN hV) (.eqRefl _)) (.eqRefl _) (.eqRefl _) compare

#print axioms right_suffix_refinement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightRefinement
