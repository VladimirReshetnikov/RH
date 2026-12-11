import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightCommonQuadrature
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.SpecializeTactic

/-! Factor a shared compact quadrature out of the literal native coefficient sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightDirichletPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaEulerHeadShift (subst_shifted)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody sum_multiply subst_sum)
open GaussianRationalFubini (columnFirst)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open TwistThetaCandidateReadback (primeCharacter subst_primeCharacter)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase subst_rawPhase)
open TwistThetaRightTimeKernel (column_factor quadrature subst_kernelData)
open TwistThetaRightTransposition (coefficient_first matrixBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst TwistThetaRightDilatedCommonClock.coefficient [subst_rawPhase, subst_shifted]

def term (f : PTm 2) (k d x r w B : PTm n) : PTm n :=
  qmul (qmul (primeCharacter d (succ k)) (inst2 f k x)) (coefficient k r w B)

ipra_subst term [subst_primeCharacter, subst_inst2, subst_coefficient]

def prefixData (d x r w B : PTm n) : PTm n := pairT (pairT d x) (pairT (pairT r w) B)

ipra_subst prefixData

def prefixBody (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let c := fstT b
  term f (var 0) (fstT a) (sndT a) (fstT c) (sndT c) (sndT b)

def dirichletPrefix (f : PTm 2) (C d x r w B : PTm n) : PTm n :=
  sum (prefixBody f) C (prefixData d x r w B)

theorem term_at (f : PTm 2) (k d x r w B : PTm n) :
    Γ ⊢[PRAAx] inst2 (prefixBody f) k (prefixData d x r w B) ≐ term f k d x r w B := by
  let args := prefixData d x r w B
  let a := fstT args
  let b := sndT args
  let c := fstT b
  have ha : Γ ⊢[PRAAx] a ≐ pairT d x := by ipra_pair_simp using [a, args, prefixData]
  have hb : Γ ⊢[PRAAx] b ≐ pairT (pairT r w) B := by ipra_pair_simp using [b, args, prefixData]
  have hc : Γ ⊢[PRAAx] c ≐ pairT r w := (congrFstT hb).eqTrans (fst_pair _ _)
  change Γ ⊢[PRAAx] Syn.subst ![k,args] (prefixBody f) ≐ _
  simp only [prefixBody, subst_term, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (term f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))
    with [Prf.eqRefl k, (congrFstT ha).eqTrans (fst_pair _ _), (congrSndT ha).eqTrans (snd_pair _ _),
      (congrFstT hc).eqTrans (fst_pair _ _), (congrSndT hc).eqTrans (snd_pair _ _),
      (congrSndT hb).eqTrans (snd_pair _ _)] using [subst_term]

/-- All literal native coefficient samples have the same norm cap. -/
def amplitudeCap (f : PTm 2) (C x M : PTm n) : Fm PTm n :=
  let sh (u : PTm n) := Syn.shift u
  .all (lt (var 0) (sh C) ⟶ bounded (inst2 f (var 0) (sh x)) (sh M) one)

ipra_subst amplitudeCap [Syn.subst_shift, Syn.shift_subst, subst_inst2, subst_bounded]

/-- Every original time column has the same error bound against a shared
compact quadrature times the reciprocal power at its literal coefficient. -/
def columnRates (H C V j p z r w B Q A D : PTm n) : Fm PTm n :=
  let sh (u : PTm n) := Syn.shift u
  let k : PTm (n+1) := var 0
  .all (lt k (sh C) ⟶ distanceBounded
    (quadrature gridPhase (sh H) k (sh V) (sh j) (sh p) (sh z)
      (TwistThetaRightPhase.gridData (sh r) (sh w) (sh B) (sh V)))
    (qmul (coefficient k (sh r) (sh w) (sh B)) (sh Q)) (sh A) (sh D))

/-- Transpose the actual complete grid, transport its column errors through
the original character coefficients, and factor out the common quadrature. -/
theorem origin_grid_against_prefix (f : PTm 2) (H C d V j p x z r w B Q M A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hA : Γ ⊢[PRAAx] amplitudeCap f C x M)
    (hColumns : Γ ⊢[PRAAx] columnRates H C V j p z r w B Q A D) :
    Γ ⊢[PRAAx] distanceBounded
      (originGrid f gridPhase H C d V j p x z (TwistThetaRightPhase.gridData r w B V))
      (qmul Q (dirichletPrefix f C d x r w B)) (C*(M*A)) D := by
  let y := TwistThetaRightPhase.gridData r w B V
  let data := TwistThetaRightOriginGrid.gridData C d V j p x z y
  let mat := matrixBody f gridPhase
  let wgt := prefixBody f
  let args := prefixData d x r w B
  have left := coefficient_first (Γ := Γ) f gridPhase H C d V j p x z y
  have right := sum_multiply (Γ := Γ) wgt Q C args
  have h : Γ ⊢[PRAAx] distanceBounded (columnFirst mat H C data)
      (sum (multiplyBody wgt) C (pairT Q args)) (C*(M*A)) D := by
    unfold columnRates at hColumns
    unfold amplitudeCap at hA
    ipra_qsum_dist [hi] with [hA, hColumns, hD]
      using [mat, wgt, data, y, args, prefixData, TwistThetaRightOriginGrid.subst_gridData,
        TwistThetaRightPhase.subst_gridData, quadrature, subst_kernelData, subst_sum,
        subst_qmul, subst_coefficient, subst_inst2, subst_bounded, GaussianRationalMetric.subst_distanceBounded,
        Syn.subst_subst, Syn.up_succ, Syn.shift_subst, Syn.subst_shift]
    ipra_scope k sh Δ
    let y := TwistThetaRightPhase.gridData (sh r) (sh w) (sh B) (sh V)
    let weight := qmul (primeCharacter (sh d) (succ k)) (inst2 f k (sh x))
    let power := coefficient k (sh r) (sh w) (sh B)
    ipra_specialize hA at k as amp with [hi] using [subst_inst2, Syn.subst_subst, Syn.up_succ]
    ipra_specialize hColumns at k as near with [hi] using [quadrature, subst_kernelData, subst_sum,
      TwistThetaRightPhase.subst_gridData, subst_coefficient, subst_qmul, Syn.subst_subst, Syn.up_succ]
    have cap : Δ ⊢[PRAAx] bounded weight (sh M) one := by
      have product := bounded_product_one_left (le_refl one) (character_unit (sh d) (succ k)) amp
      exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) product
    have l := column_factor (Γ := Δ) f gridPhase (sh H) (sh C) k (sh d) (sh V) (sh j) (sh p) (sh x) (sh z) y
    have rr := (qmul_associative (Γ := Δ) weight power (sh Q)).eqSymm.eqTrans
      ((qmul_commutative (qmul weight power) (sh Q)).eqTrans
        (qmul_congr (.eqRefl (sh Q)) (term_at f k (sh d) (sh x) (sh r) (sh w) (sh B)).eqSymm))
    exact distance_congr l.eqSymm rr (.eqRefl _) (.eqRefl _) (distance_mul_left_one hD cap near)
  exact distance_congr left.eqSymm right (.eqRefl _) (.eqRefl _) h

#print axioms origin_grid_against_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightDirichletPrefix
