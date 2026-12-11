import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalTruncation

/-! Replacing the product of sampled conjugate phases by the original
phase at the additive shift leaves the exact Legendre autocorrelation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryGaussPhase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_add_mul)
open CharacterRootConjugateComplement (root_inner_product innerProductBudget)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalConjugation (point point_bound point_mul)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (row column row_entry column_entry rowFirst row_sum_at rowBody rowSumBody)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalReciprocal (bounded_product_one bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_bounded)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaOrdinaryGaussCorrelation (correlationBody correlation_row correlation_fold)
open TwistThetaOrdinaryGaussRows (pairedMatrix paired_entry gaussEntry)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaPairExpansion (signedPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shiftedPhaseMatrix : PTm 3 :=
  let d := var 2
  qmul (rootSample (sndT d) (fstT d) (var 1)) (inst2 correlationBody (var 0) (pairT (fstT d) (var 1)))

private theorem shifted_phase_at (P p x h : PTm n) :
    Γ ⊢[PRAAx] inst3 shiftedPhaseMatrix x h (pairT P p) ≐ qmul (rootSample p P h) (inst2 correlationBody x (pairT P h)) := by
  simp only [shiftedPhaseMatrix, inst3, subst_qmul, subst_rootSample, subst_inst2, subst_pairT, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (qmul (rootSample (var 0) (var 1) (var 2)) (inst2 correlationBody (var 3) (pairT (var 1) (var 2))) : PTm 4)
    with [snd_pair P p, fst_pair P p, .eqRefl h, .eqRefl x] using [subst_qmul, subst_rootSample, subst_inst2]

private theorem normalized_shift (P x h : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hx : Γ ⊢[PRAAx] lt x P) (hh : Γ ⊢[PRAAx] lt h P) :
    Γ ⊢[PRAAx] rem (rem (x+h) P+monus P (rem x P)) P ≐ h := by
  have pos := Common.pos_of_one_le hP
  have xRead := (Division.div_mod_of_lt pos hx).andE₂
  have index : Γ ⊢[PRAAx] x+h+monus P x ≐ P*one+h :=
    (by ipra_ring : Γ ⊢[PRAAx] x+h+monus P x ≐ (x+monus P x)+h).eqTrans
      ((congrAdd (eq_add_of_le (le_of_lt hx)).eqSymm (.eqRefl h)).eqTrans (by ipra_ring))
  have remRead : Γ ⊢[PRAAx] rem (rem (x+h) P+monus P (rem x P)) P ≐ rem (x+h+monus P x) P :=
    rem_add_congr pos (Division.rem_idempotent pos) (congrAp2 remF (congrMonus (.eqRefl P) xRead) (.eqRefl P))
  exact remRead.eqTrans ((congrAp2 remF index (.eqRefl P)).eqTrans
    ((rem_add_mul pos one h).eqTrans (Division.div_mod_of_lt pos hh).andE₂))

private theorem paired_distance_at (P p x h s : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P)
    (hx : Γ ⊢[PRAAx] lt x P) (hh : Γ ⊢[PRAAx] lt h P)
    (clock : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (inst3 pairedMatrix x h (pairT P p)) (inst3 shiftedPhaseMatrix x h (pairT P p))
      innerProductBudget (unit s) := by
  let a := rem (x+h) P
  let b := rem x P
  let A := rootSample p P a
  let B := rootSample p P b
  let C := rootSample p P h
  let X := primeCharacter P (x+h)
  let Y := primeCharacter P x
  let w := qmul X (point Y)
  have hP := le_trans Common.one_le_two hp.andE₁
  have pos := Common.pos_of_one_le hP
  have near := root_inner_product p P a b s hP (div_mod_at (x := x+h) pos).andE₂ (div_mod_at (x := x) pos).andE₂ clock
  have phase : Γ ⊢[PRAAx] rootSample p P (rem (a+monus P b) P) ≐ C := by
    change Γ ⊢[PRAAx] rootSample p P (rem (rem (x+h) P+monus P (rem x P)) P) ≐ rootSample p P h
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, .eqRefl P, normalized_shift P x h hP hx hh]
      using [subst_rootSample]
  have hy := character_unit (Γ := Γ) P x
  have cap := bound_congr (.eqRefl w) (one_mul one) (.eqRefl one)
    (bounded_product_one (character_unit P (x+h)) (point_bound Y one one (le_refl one) hy))
  have first := (paired_entry (Γ := Γ) P p x h).eqTrans
    ((qmul_congr (.eqRefl (qmul X A)) (point_mul Y B)).eqTrans (qmul_shuffle X A (point Y) (point B)))
  have second := (shifted_phase_at (Γ := Γ) P p x h).eqTrans
    ((qmul_congr (.eqRefl C) (correlation_row P h x hp).eqSymm).eqTrans (qmul_commutative C w))
  exact distance_congr first.eqSymm second.eqSymm (one_mul _) (.eqRefl _)
    (distance_mul_left_one (unit_positive s) cap (distance_congr (.eqRefl _) phase (.eqRefl _) (.eqRefl _) near))

private theorem subst_phase_floor {m : ℕ} (σ : Fin n → PTm m) (s : PTm n) :
    Syn.subst σ (phasePrecisionFloor s) = phasePrecisionFloor (Syn.subst σ s) := by
  simp [phasePrecisionFloor]

private theorem subst_inner_budget {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (innerProductBudget : PTm n) = (innerProductBudget : PTm m) := by
  simp only [innerProductBudget, CharacterRootConjugateComplement.conjugateBudget,
    CharacterCyclicRootMultiplication.cyclicProductBudget, CharacterRootComplement.complementProductBudget,
    CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget,
    two, one, pw, subst_ap2, PTm.subst_mul, PTm.subst_add, PTm.subst_num, PTm.subst_succ, PTm.subst_zero]

private theorem row_phase_distance (P p s x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P)
    (hx : Γ ⊢[PRAAx] lt x P) (clock : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (row pairedMatrix x P (pairT P p)) (row shiftedPhaseMatrix x P (pairT P p))
      (P*innerProductBudget) (unit s) := by
  apply qsum_distance_bounded _ _ _ _ _ _ _ (unit_positive s)
  ipra_enter [hh] with [hp, clock, hx]
    using [LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, subst_phase_floor, subst_unit, subst_inner_budget]
  ipra_scope h sh Δ
  simpa only [h, sh, Syn.shift, GaussianRationalFubini.row_body_at] using
    distance_congr (row_entry pairedMatrix (sh x) h (pairT (sh P) (sh p))).eqSymm
      (row_entry shiftedPhaseMatrix (sh x) h (pairT (sh P) (sh p))).eqSymm (.eqRefl _) (.eqRefl _)
      (paired_distance_at (sh P) (sh p) (sh x) h (sh s) hp hx hh clock)

/-- The norm square's two finite folds spend exactly one root-product
error for each actual residue and shift. -/
theorem shifted_phase_distance (P p s : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P)
    (clock : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (rowFirst pairedMatrix P P (pairT P p)) (rowFirst shiftedPhaseMatrix P P (pairT P p))
      (P*(P*innerProductBudget)) (unit s) := by
  apply qsum_distance_bounded _ _ _ _ _ _ _ (unit_positive s)
  ipra_enter [hx] with [hp, clock]
    using [LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime, subst_phase_floor, subst_unit, subst_inner_budget]
  ipra_scope x sh Δ
  simpa only [x, sh, Syn.shift, GaussianRationalFubini.row_sum_body_at] using
    distance_congr (row_sum_at pairedMatrix x (sh P) (pairT (sh P) (sh p))).eqSymm
      (row_sum_at shiftedPhaseMatrix x (sh P) (pairT (sh P) (sh p))).eqSymm (.eqRefl _) (.eqRefl _)
      (row_phase_distance (sh P) (sh p) (sh s) x hp hx clock)

/-- Each phase column factors as its original additive root times the
complete native Legendre autocorrelation. -/
theorem shifted_phase_column (P p h : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) :
    Γ ⊢[PRAAx] column shiftedPhaseMatrix h P (pairT P p) ≐
      qmul (rootSample p P h) (signedPoint (P*eqb (rem h P) zero) one) := by
  let a := rootSample p P h
  let d := pairT P h
  refine (?_ : Γ ⊢[PRAAx] _ ≐ sum (multiplyBody correlationBody) P (pairT a d)).eqTrans ?_
  · ipra_qsum_congr [_hx] using [a, d, subst_rootSample]
    ipra_scope x sh Δ
    exact shifted_phase_at (sh P) (sh p) x (sh h)
  · exact (sum_multiply correlationBody a P d).eqTrans (qmul_congr (.eqRefl a) (correlation_fold P h hp odd))

#print axioms shifted_phase_distance
#print axioms shifted_phase_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryGaussPhase
