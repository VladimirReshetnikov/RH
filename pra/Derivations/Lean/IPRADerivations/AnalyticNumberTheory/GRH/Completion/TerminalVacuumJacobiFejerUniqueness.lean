import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerShiftedSpectrum
import IPRADerivations.Core.BinderTactics

/-! A quantitative Fejér uniqueness comparison on a common native
grid. A scalar factor can be left undetermined in the coefficient
comparison and later fixed by the value at the origin. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFejerUniqueness

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalHorner (qmul canonical positive_product)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRiemannRefinement (weight weight_bound)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open QSumTactics (qsum_distance_bounded qsum_compile_mul_left qsum_read_mul_left)
open TwistThetaCyclicFourierShift (coefficient shiftPhase subst_coefficient)
open TwistThetaFejerPeriodizedSpectrum (pairFrequency subst_pairFrequency)
open TwistThetaFejerShiftedSpectrum (pairBody pair_at synthesis synthesisData subst_synthesisData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)

def modeMatch (f g : PTm 2) (p P M x y c E D t : PTm n) : Fm PTm n :=
  let j := pairFrequency P M t
  distanceBounded (coefficient f p P j x) (qmul c (coefficient g p P j y)) E D

def coefficientRows (f g : PTm 2) (p P M x y c E D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (M*M)) ⟶ modeMatch f g (Syn.shift p) (Syn.shift P) (Syn.shift M)
    (Syn.shift x) (Syn.shift y) (Syn.shift c) (Syn.shift E) (Syn.shift D) (var 0))

ipra_subst modeMatch [subst_pairFrequency,subst_coefficient]

private theorem phase_bound (p P j a : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] bounded (shiftPhase p P j a) C one := by
  have h := Common.pos_of_one_le hP
  exact root_sample_bounded p P _ hP (le_of_lt (div_mod_at (x := j*monus P a) h).andE₂)

private theorem commute_middle (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul b c) ≐ qmul b (qmul a c) :=
  (qmul_associative a b c).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative a b) (.eqRefl _)).eqTrans (qmul_associative b a c))

private theorem pair_compare (f g : PTm 2) (p P M a x y c E D t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] modeMatch f g p P M x y c E D t) :
    Γ ⊢[PRAAx] distanceBounded (inst2 (pairBody f) t (synthesisData p P M a x))
      (inst2 (multiplyBody (pairBody g)) t (pairT c (synthesisData p P M a y))) (C*E) D := by
  let j := pairFrequency P M t
  let phase := shiftPhase p P j a
  let z := coefficient g p P j y
  have close := distance_mul_left_one hD (phase_bound p P j a hP) h
  have left := pair_at (Γ := Γ) f p P M a x t
  have right := qsum_read_mul_left (pairBody g) c t (synthesisData p P M a y) (pair_at (Γ := Γ) g p P M a y t)
  exact distance_congr left.eqSymm ((commute_middle phase c z).eqTrans right.eqSymm)
    (.eqRefl _) (.eqRefl _) close

/-- Compare the two shifted Fejér syntheses when all the participating
integer coefficients agree to the stated tolerance after one scaling. -/
theorem synthesis_close (f g : PTm 2) (p P M a x y c E D : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] coefficientRows f g p P M x y c E D) :
    Γ ⊢[PRAAx] distanceBounded
      (synthesis f p P M a x) (qmul c (synthesis g p P M a y)) (M*(C*E)) D := by
  let X := synthesisData p P M a x
  let Y := pairT c (synthesisData p P M a y)
  let V := M*M
  let W := weight one one M
  let A := C*E
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift V) ⟶
      distanceBounded (inst2 (pairBody f) (var 0) (Syn.shift X))
        (inst2 (multiplyBody (pairBody g)) (var 0) (Syn.shift Y)) (Syn.shift A) (Syn.shift D)) := by
    unfold coefficientRows at h
    refine .allI (.impI ?_)
    let sh := fun (z : PTm n) => Syn.shift z
    let t : PTm (n+1) := var 0
    let Δ := lt t (sh V) :: Γ.map Fm.shift
    have guard : Δ ⊢[PRAAx] lt t (sh (M*M)) := Prf.hyp0
    have r : Δ ⊢[PRAAx] modeMatch f g (sh p) (sh P) (sh M) (sh x) (sh y) (sh c) (sh E) (sh D) t :=
      h.allOpen.wk.impE guard
    have core := pair_compare f g (sh p) (sh P) (sh M) (sh a) (sh x) (sh y) (sh c) (sh E) (sh D) t
      (Order.shift_one_le hP).wk (Order.shift_one_le hD).wk r
    simpa only [V,X,Y,A,sh,t,Δ,Syn.shift,subst_synthesisData,subst_pairT,PTm.subst_mul,pw,subst_ap2,PTm.subst_num]
      using core
  have big := qsum_distance_bounded (pairBody f) (multiplyBody (pairBody g)) V X Y A D hD rows
  have hW := positive_product (Γ := Γ) one M (le_refl one) hM
  have scaled := distance_mul_left hW hD (weight_bound one one M (le_refl one) hM) big
  have coeff : Γ ⊢[PRAAx] le ((one*(V*A))*D) ((M*A)*((one*M)*D)) := by
    unfold V
    apply le_of_eq_add (d := zero)
    ipra_ring
  have reclaim := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hW hD) hD coeff scaled
  have read : Γ ⊢[PRAAx] qmul W (sum (multiplyBody (pairBody g)) V Y) ≐ qmul c (synthesis g p P M a y) :=
    (qmul_congr (.eqRefl W) (qsum_compile_mul_left c (pairBody g) V (synthesisData p P M a y) (.eqRefl _)).eqSymm).eqTrans
      (commute_middle W c (sum (pairBody g) V (synthesisData p P M a y)))
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) reclaim

/-- A scaled comparison at the origin and at an arbitrary point
removes the unknown scalar when both section values at zero are one. -/
theorem remove_scale (c u v A B D M : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] canonical c)
    (hv : Γ ⊢[PRAAx] canonical v) (bound : Γ ⊢[PRAAx] bounded v M one)
    (origin : Γ ⊢[PRAAx] distanceBounded qone (qmul c qone) B D)
    (point : Γ ⊢[PRAAx] distanceBounded u (qmul c v) A D) :
    Γ ⊢[PRAAx] distanceBounded u v (A+M*B) D := by
  have near := distance_symmetric _ _ _ _ hD
    (distance_congr (.eqRefl _) (qmul_one_right c hc) (.eqRefl _) (.eqRefl _) origin)
  have last := distance_mul_left_one hD bound near
  have dst := qmul_one_right v hv
  exact distance_triangle_same _ _ _ _ _ _ hD point
    (distance_congr (qmul_commutative _ _) dst (.eqRefl _) (.eqRefl _) last)

#print axioms synthesis_close
#print axioms remove_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFejerUniqueness
