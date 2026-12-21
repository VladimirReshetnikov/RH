import IPRADerivations.Foundations.NearestMultiple
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.Multiplicative
import IPRADerivations.Foundations.GapDecision

/-!
# Actual nearest signed coordinate on a protected rational mesh

The signed original coordinate is (P-Q)/D. Its numerical box conditions
place it in [-R,R]. An actual shifted quotient rounds it to the nearest
mesh index, including both endpoints. Division with remainder derives
both the protected index range and the half-mesh squared error. No
rounding, search or output law is a premise.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalGridRounding

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open LeanProofs.IPRA.Probability.MedianWeighted (le_add_ad)
open GaussianRationalHorner (positive_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def box (P Q D R : PTm n) : Fm PTm n := le Q (P+R*D) ⋏ le P (Q+R*D)
def shifted (P Q D R : PTm n) : PTm n := monus (P+R*D) Q
def dividend (P Q D R M : PTm n) : PTm n := two*M*shifted P Q D R+D
def index (P Q D R M : PTm n) : PTm n := quo (dividend P Q D R M) (two*D)
def coordinate (P Q D R M : PTm n) : ZT n := ZT.ofNat (index P Q D R M)-ZT.ofNat (R*M)
def error (P Q D R M : PTm n) : ZT n :=
  ZT.ofNat M*(ZT.ofNat P-ZT.ofNat Q)-ZT.ofNat D*coordinate P Q D R M

def residual (P Q D R M : PTm n) : PTm n := rem (dividend P Q D R M) (two*D)
ipra_subst box
ipra_subst shifted
ipra_subst dividend
ipra_subst index
ipra_subst coordinate
ipra_subst error
ipra_subst residual

theorem shifted_identity (P Q D R : PTm n) (h : Γ ⊢[PRAAx] box P Q D R) : Γ ⊢[PRAAx]
    P+R*D ≐ Q+shifted P Q D R := eq_add_of_le (.andE₁ h)

/-- Subtracting the translation from the stored index recovers the signed value. -/
theorem shifted_eq (a : ZT n) (D R E : PTm n) (h : Γ ⊢[PRAAx] box a.pos a.neg D R)
    (e : Γ ⊢[PRAAx] R*D ≐ E) :
    Γ ⊢[PRAAx] ZT.eq a ⟨shifted a.pos a.neg D R,E⟩ :=
  (congrAdd (.eqRefl a.pos) e.eqSymm).eqTrans ((shifted_identity _ _ _ _ h).eqTrans (add_comm _ _))

theorem signed_absolute (P Q : PTm n) : Γ ⊢[PRAAx]
    zabs (ZT.ofNat P-ZT.ofNat Q) ≐ monus P Q+monus Q P := by
  change Γ ⊢[PRAAx] monus (P+zero) (zero+Q)+monus (zero+Q) (P+zero) ≐ _
  exact congrAdd (congrMonus (add_zero P) (zero_add Q)) (congrMonus (zero_add Q) (add_zero P))

private theorem neg_bound (a : ZT n) : Γ ⊢[PRAAx] le a.neg (a.pos+zabs a) :=
  le_congr (.eqRefl _) (congrAdd (.eqRefl _) (add_comm _ _)) (le_add_ad a.neg a.pos)

theorem box_of_signed (a : ZT n) (D R : PTm n) (h : Γ ⊢[PRAAx] le (zabs a) (R*D)) :
    Γ ⊢[PRAAx] box a.pos a.neg D R :=
  .andI (le_trans (neg_bound a) (add_le_add_left _ h))
    (le_trans (le_add_ad a.pos a.neg) (add_le_add_left _ h))

theorem box_of_absolute (P Q D R : PTm n)
    (h : Γ ⊢[PRAAx] le (zabs (ZT.ofNat P-ZT.ofNat Q)) (R*D)) : Γ ⊢[PRAAx] box P Q D R :=
  box_of_signed ⟨P,Q⟩ D R (le_congr (signed_absolute P Q) (.eqRefl _) h)

/-- Inside the middle half of a signed box, the translated index is at least
half the distance from the lower endpoint to the center. -/
theorem coordinate_box (a : ZT n) (D R : PTm n) (h : Γ ⊢[PRAAx] le (two*zabs a) (R*D)) :
    Γ ⊢[PRAAx] box a.pos a.neg D R ⋏ le (R*D) (two*shifted a.pos a.neg D R) := by
  have b := box_of_signed a D R
    (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (zabs a) Common.one_le_two)) h)
  have q := neg_bound (Γ := Γ) a
  refine .andI b ?_
  apply le_of_eq_add (d := monus (R*D) (two*zabs a)+two*monus (a.pos+zabs a) a.neg)
  ipra_lc natEq (eq_add_of_le h)+2*natEq (eq_add_of_le q)-2*natEq (shifted_identity _ _ _ _ b)

theorem shifted_bound (P Q D R : PTm n) (h : Γ ⊢[PRAAx] box P Q D R) : Γ ⊢[PRAAx]
    le (shifted P Q D R) (two*R*D) := by
  apply le_of_eq_add (d := monus (Q+R*D) P)
  ipra_lc natEq (shifted_identity P Q D R h)+natEq (eq_add_of_le (.andE₂ h))

theorem division (P Q D R M : PTm n) (hD : Γ ⊢[PRAAx] le one D) : Γ ⊢[PRAAx]
    (dividend P Q D R M ≐ two*D*index P Q D R M+residual P Q D R M) ⋏
      lt (residual P Q D R M) (two*D) :=
  div_mod_at (x := dividend P Q D R M)
    (RationalIntegerNormalization.positive_form (positive_product two D (le_succ_self one) hD))

theorem dividend_bound (P Q D R M : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] box P Q D R) : Γ ⊢[PRAAx]
    lt (dividend P Q D R M) ((two*D)*succ (two*R*M)) := by
  have first : Γ ⊢[PRAAx] le (dividend P Q D R M) (two*M*(two*R*D)+D) :=
    add_le_add_right D (mul_le_mul_left (two*M) (shifted_bound P Q D R h))
  have next : Γ ⊢[PRAAx] lt (two*M*(two*R*D)+D) ((two*D)*succ (two*R*M)) := by
    apply le_of_eq_add (d := monus D one)
    ipra_lc natEq (eq_add_of_le hD)
  exact lt_of_le_of_lt first next

theorem index_bound (P Q D R M : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] box P Q D R) : Γ ⊢[PRAAx]
    le (index P Q D R M) (two*R*M) := by
  have q := LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative.quo_lt
    (RationalIntegerNormalization.positive_form (positive_product two D (le_succ_self one) hD))
    (dividend_bound P Q D R M hD h)
  exact (succ_monus_succ (index P Q D R M) (two*R*M)).eqSymm.eqTrans q

/-- The doubled signed rounding error is the actual remainder minus D. -/
theorem error_value (P Q D R M : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] box P Q D R) :
    (2 : Groth (IPRA.Q Γ))*ZT.toZ Γ (error P Q D R M) = 𝔞(residual P Q D R M)-𝔞(D) := by
  have eq := natEq (.andE₁ (division P Q D R M hD))
  have shift := natEq (shifted_identity P Q D R h)
  simp only [dividend] at eq
  simp only [error,coordinate,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  linear_combination eq+2*𝔞(M)*shift

/-- A derived half-mesh error: four times its square is at most D squared.
The mesh numerator, signed coordinate, radius and error may all vanish. -/
theorem error_square (P Q D R M : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] box P Q D R) : Γ ⊢[PRAAx]
    le ((two*two)*(zabs (error P Q D R M)*zabs (error P Q D R M))) (D*D) := by
  have twice := error_value P Q D R M hD h
  have bound := natEq (eq_add_of_le (le_of_lt (.andE₂ (division P Q D R M hD))))
  have square := zabs_sq (Γ := Γ) (error P Q D R M)
  apply le_of_eq_add (d := residual P Q D R M*(monus (two*D) (residual P Q D R M)))
  apply deriveNat
  ipra_simps
  rw [square]
  linear_combination -(𝔞(residual P Q D R M)-𝔞(D)+2*ZT.toZ Γ (error P Q D R M))*twice+
    𝔞(residual P Q D R M)*bound

theorem half_step (P Q D R M : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] box P Q D R) :
    Γ ⊢[PRAAx] le (two*zabs (error P Q D R M)) D := by
  apply Common.le_of_sq_le
  exact le_congr (by ipra_ring) (.eqRefl _) (error_square _ _ _ _ _ hD h)

/-- The chosen coordinate is at least as close as every integer index,
including candidates outside the protected mesh. -/
theorem best_coordinate (P Q D R M : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] box P Q D R) : Γ ⊢[PRAAx] le (zabs (error P Q D R M))
      (zabs (ZT.ofNat M*(ZT.ofNat P-ZT.ofNat Q)-ZT.ofNat D*a)) :=
  Foundations.NearestMultiple.best (half_step P Q D R M hD h) a

def output (P Q D R M : PTm n) : PTm n := pairT (index P Q D R M)
  (pairT (shifted P Q D R) (residual P Q D R M))
def outputF : PR 5 := PTm.toPR (output (var 0) (var 1) (var 2) (var 3) (var 4))
def run (P Q D R M : PTm n) : PTm n := PTm.app outputF ![P,Q,D,R,M]
ipra_subst output
ipra_subst run

theorem program_at (P Q D R M : PTm n) : Γ ⊢[PRAAx] run P Q D R M ≐ output P Q D R M := by
  simpa [run,outputF] using toPR_eq (Γ := Γ) (output (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) ![P,Q,D,R,M]
theorem returned_index (P Q D R M : PTm n) : Γ ⊢[PRAAx] fstT (run P Q D R M) ≐ index P Q D R M :=
  (program_at P Q D R M).fstE
theorem returned_shifted (P Q D R M : PTm n) : Γ ⊢[PRAAx] fstT (sndT (run P Q D R M)) ≐ shifted P Q D R :=
  (congrFst (congrSnd (program_at P Q D R M))).eqTrans (snd_pair _ _).fstE
theorem returned_residual (P Q D R M : PTm n) : Γ ⊢[PRAAx] sndT (sndT (run P Q D R M)) ≐ residual P Q D R M :=
  (congrSnd (congrSnd (program_at P Q D R M))).eqTrans (snd_pair _ _).sndE

theorem actual_nearest_coordinate_range_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (le one (var 2) ⟶ box (var 0) (var 1) (var 2) (var 3) ⟶
      le (index (var 0) (var 1) (var 2) (var 3) (var 4)) (two*var 3*var 4)) :=
  closeUniv 5 (.impI (.impI (index_bound _ _ _ _ _ Prf.hyp1 Prf.hyp0)))
theorem actual_nearest_coordinate_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (le one (var 2) ⟶ box (var 0) (var 1) (var 2) (var 3) ⟶
      le ((two*two)*(zabs (error (var 0) (var 1) (var 2) (var 3) (var 4))*zabs (error (var 0) (var 1) (var 2) (var 3) (var 4)))) (var 2*var 2)) :=
  closeUniv 5 (.impI (.impI (error_square _ _ _ _ _ Prf.hyp1 Prf.hyp0)))
theorem actual_coordinate_box_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (le (zabs (ZT.ofNat (var 0)-ZT.ofNat (var 1))) (var 3*var 2) ⟶ box (var 0) (var 1) (var 2) (var 3)) :=
  closeUniv 4 (.impI (box_of_absolute _ _ _ _ Prf.hyp0))
theorem actual_nearest_coordinate_program_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (run (var 0) (var 1) (var 2) (var 3) (var 4) ≐ output (var 0) (var 1) (var 2) (var 3) (var 4)) :=
  closeUniv 5 (program_at _ _ _ _ _)
theorem actual_returned_coordinate_range_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (le one (var 2) ⟶ box (var 0) (var 1) (var 2) (var 3) ⟶
      le (fstT (run (var 0) (var 1) (var 2) (var 3) (var 4))) (two*var 3*var 4)) :=
  closeUniv 5 (.impI (.impI (le_congr (returned_index _ _ _ _ _).eqSymm (.eqRefl _)
    (index_bound _ _ _ _ _ Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianRationalGridRounding
