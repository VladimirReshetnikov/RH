import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFejerModeAddress

/-! The signed Fourier coefficient packet produced by the
half-integer recurrence is the packet read by ordinary Fejér
synthesis after dephasing. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedFejerRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_range)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open TerminalVacuumJacobiFejerModeAddress (signedMode coefficient_at_pair)
open TerminalVacuumJacobiFejerUniqueness (coefficientRows modeMatch)
open TerminalVacuumJacobiFourierDephase (signedCoefficient dephaseBody dephaseData dephase_at label halfPhase halfIndex coefficient_transport)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedMatch (f g : PTm 2) (p P M x y c A D t : PTm n) : Fm PTm n :=
  let j := signedMode M t
  distanceBounded (signedCoefficient f p P j x) (qmul c (signedCoefficient g p P j y)) A D

def signedRows (f g : PTm 2) (p P M x y c A D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (M*M)) ⟶ signedMatch f g (Syn.shift p) (Syn.shift P) (Syn.shift M)
    (Syn.shift x) (Syn.shift y) (Syn.shift c) (Syn.shift A) (Syn.shift D) (var 0))

def cost (A Bf Bg U : PTm n) :=
  Bf*TerminalVacuumSignedPhaseAdd.budget+A+U*(Bg*TerminalVacuumSignedPhaseAdd.budget)

ipra_subst cost [TerminalVacuumSignedPhaseAdd.subst_budget]

private theorem row (f g : PTm 2) (p P M x y c A Bf Bg U s t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (small : Γ ⊢[PRAAx] le M P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) (scale : Γ ⊢[PRAAx] bounded c U one)
    (capsF : Γ ⊢[PRAAx] summandsBounded f P x Bf one) (capsG : Γ ⊢[PRAAx] summandsBounded g P y Bg one)
    (near : Γ ⊢[PRAAx] signedMatch f g p P M x y c A (unit s) t) :
    Γ ⊢[PRAAx] modeMatch (dephaseBody f) (dephaseBody g) p P M (dephaseData p P x) (dephaseData p P y) c
      (cost A Bf Bg U) (unit s) t := by
  let j := signedMode M t
  have hS := unit_positive (Γ := Γ) s
  have readF := coefficient_at_pair (dephaseBody f) p P M t (dephaseData p P x) hP hM small
  have readG := coefficient_at_pair (dephaseBody g) p P M t (dephaseData p P y) hP hM small
  have shiftedF := coefficient_transport f p P s Bf x j hP hp capsF
  have shiftedG := coefficient_transport g p P s Bg y j hP hp capsG
  have first := distance_triangle_same _ _ _ _ _ _ hS shiftedF near
  have final := distance_triangle_same _ _ _ _ _ _ hS first
    (distance_mul_left_one hS scale (distance_symmetric _ _ _ _ hS shiftedG))
  exact distance_congr readF.eqSymm (qmul_congr (.eqRefl _) readG.eqSymm) (.eqRefl _) (.eqRefl _) final

/-- All of the actual mode pairs used by synthesis inherit the
same scaled coefficient budget after the half-frequency conversion. -/
theorem dephased_rows (f g : PTm 2) (p P M x y c A Bf Bg U s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (small : Γ ⊢[PRAAx] le M P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) (scale : Γ ⊢[PRAAx] bounded c U one)
    (capsF : Γ ⊢[PRAAx] summandsBounded f P x Bf one) (capsG : Γ ⊢[PRAAx] summandsBounded g P y Bg one)
    (h : Γ ⊢[PRAAx] signedRows f g p P M x y c A (unit s)) :
    Γ ⊢[PRAAx] coefficientRows (dephaseBody f) (dephaseBody g) p P M (dephaseData p P x) (dephaseData p P y) c
      (cost A Bf Bg U) (unit s) := by
  unfold signedRows at h
  unfold coefficientRows
  refine .allI (.impI ?_)
  let sh := fun (z : PTm n) => Syn.shift z
  let t : PTm (n+1) := var 0
  let Δ := lt t (sh (M*M)) :: Γ.map Fm.shift
  have pp : Δ ⊢[PRAAx] le (phasePrecisionFloor (sh s)) (sh p) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_phasePrecisionFloor] using hp.shift.wk
  have bound : Δ ⊢[PRAAx] bounded (sh c) (sh U) one := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,GaussianRationalMetric.subst_bounded,one,PTm.subst_succ,PTm.subst_zero]
      using scale.shift.wk
  have cf : Δ ⊢[PRAAx] summandsBounded f (sh P) (sh x) (sh Bf) one := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_summandsBounded,one,PTm.subst_succ,PTm.subst_zero] using capsF.shift.wk
  have cg : Δ ⊢[PRAAx] summandsBounded g (sh P) (sh y) (sh Bg) one := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_summandsBounded,one,PTm.subst_succ,PTm.subst_zero] using capsG.shift.wk
  have premise : Δ ⊢[PRAAx] signedMatch f g (sh p) (sh P) (sh M) (sh x) (sh y) (sh c) (sh A) (unit (sh s)) t := by
    simpa only [sh,t,Δ,Syn.shift,subst_unit] using h.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt t (sh (M*M)))
  have posted := row f g (sh p) (sh P) (sh M) (sh x) (sh y) (sh c) (sh A) (sh Bf) (sh Bg) (sh U) (sh s) t
    (Order.shift_one_le hP).wk (Order.shift_one_le hM).wk ((Order.shift_le small).wk) pp bound cf cg premise
  simpa only [sh,t,Δ,Syn.shift,TerminalVacuumJacobiFourierDephase.subst_dephaseData,subst_cost,subst_unit] using posted

/-- The dephasing keeps a uniform finite-norm bound with the native
root observation's fixed amplitude allowance. -/
theorem dephased_bound (f : PTm 2) (p P x B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (caps : Γ ⊢[PRAAx] summandsBounded f P x B one) :
    Γ ⊢[PRAAx] summandsBounded (dephaseBody f) P (dephaseData p P x) (pw (num 3) (num 8)*B) one := by
  unfold summandsBounded
  ipra_enter [hi] with [hP,caps] using [TerminalVacuumJacobiFourierDephase.subst_dephaseData,pw,PTm.subst_mul,PTm.subst_num]
  ipra_scope i sh Δ
  let N := sh P
  have hn := Common.one_le_mul two N Common.one_le_two hP
  have phase := root_sample_bounded (sh p) (two*N) _ hn (le_of_lt (remainder_range (halfIndex i) _ hn))
  have data := summand_bound_at f N (sh x) (sh B) one i caps hi
  exact bound_congr (dephase_at f (sh p) N i (sh x)).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_right (le_refl one) phase data)

#print axioms dephased_rows
#print axioms dephased_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedFejerRows
