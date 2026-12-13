import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics

/-! The arithmetic seam between a theta vertical translation and
the adjacent Fourier coefficient. Multiplication by the period's
linear phase shifts the half-integer test frequency exactly. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFourierFrequencyShift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range subst_remainder)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open QSumTactics (qsum_compile_mul_left qsum_read_mul_left qsum_distance_bounded)
open TerminalVacuumSignedPhaseAdd (phase_product)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)

def testIndex (j i : PTm n) : ZT n := -(ZT.ofNat ((two*j+one)*i))
def shiftIndex (i : PTm n) : ZT n := -(ZT.ofNat (two*i))
def turn (p N : PTm n) (a : ZT n) := rootSample p (two*N) (remainder a (two*N))
def test (p N j i : PTm n) := turn p N (testIndex j i)
def shiftPhase (p N i : PTm n) := turn p N (shiftIndex i)

ipra_subst testIndex [ZT.subst_neg,ZT.subst_ofNat]
ipra_subst shiftIndex [ZT.subst_neg,ZT.subst_ofNat]
ipra_subst turn [subst_remainder]
ipra_subst test
ipra_subst shiftPhase

private theorem order_positive (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (two*N) := Common.one_le_mul _ _ Common.one_le_two hN

theorem test_bound (p N j i : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (test p N j i) C one := by
  have h := order_positive N hN
  exact root_sample_bounded p (two*N) _ h (le_of_lt (remainder_range _ _ h))

/-- The negative test phase for the next frequency is the product
of the old test phase and the negative unit frequency phase. -/
theorem shift_test (p N j i t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (test p N j i) (shiftPhase p N i)) (test p N (succ j) i)
      TerminalVacuumSignedPhaseAdd.budget (unit t) := by
  let a := testIndex j i
  let b := shiftIndex i
  let P := two*N
  have hP := order_positive N hN
  have e : Γ ⊢[PRAAx] ZT.eq (a+b-testIndex (succ j) i) (ZT.ofNat P*ZT.ofNat zero) := by
    ipra_lc [a,b,testIndex,shiftIndex]
  exact distance_congr (.eqRefl _) (phase_congr p P _ _ _ hP e) (.eqRefl _) (.eqRefl _)
    (phase_product p P t a b hP hp)

def data (p N j x : PTm n) := pairT (pairT p N) (pairT j x)
def value (f : PTm 2) (p N j i x : PTm n) := qmul (test p N j i) (inst2 f i x)
def body (f : PTm 2) : PTm 2 :=
  value f (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))
def coefficient (f : PTm 2) (p N j x : PTm n) := sum (body f) N (data p N j x)

ipra_subst data
ipra_subst value

theorem value_at (f : PTm 2) (p N j i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (body f) i (data p N j x) ≐ value f p N j i x := by
  let X := data p N j x
  change Γ ⊢[PRAAx] Syn.subst ![i,X] (body f) ≐ value f p N j i x
  simp only [body,subst_value,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (value f (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(by ipra_pair_simp using [X,data]),(by ipra_pair_simp using [X,data]),
      (by ipra_pair_simp using [X,data]),.eqRefl _,(by ipra_pair_simp using [X,data])]
    using [subst_value]

def betaRow (f g : PTm 2) (p N x y b E M t i : PTm n) : Fm PTm n :=
  distanceBounded (qmul b (inst2 g i y)) (qmul (shiftPhase p N i) (inst2 f i x)) E (unit t) ⋏
    bounded (inst2 f i x) M one
def betaRows (f g : PTm 2) (p N x y b E M t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ betaRow f g (Syn.shift p) (Syn.shift N) (Syn.shift x) (Syn.shift y)
    (Syn.shift b) (Syn.shift E) (Syn.shift M) (Syn.shift t) (var 0))

ipra_subst betaRow
ipra_subst betaRows [Syn.subst_shift,Syn.shift_subst]

private theorem beta_cell (f g : PTm 2) (p N j x y b E M t i : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (h : Γ ⊢[PRAAx] betaRow f g p N x y b E M t i) :
    Γ ⊢[PRAAx] distanceBounded (qmul b (value g p N j i y)) (value f p N (succ j) i x)
      (C*E+M*TerminalVacuumSignedPhaseAdd.budget) (unit t) := by
  let w := test p N j i
  let m := shiftPhase p N i
  let u := inst2 f i x
  let v := inst2 g i y
  have hU := unit_positive (Γ := Γ) t
  have first := distance_mul_left_one hU (test_bound p N j i hN) h.andE₁
  have read := (qmul_associative (Γ := Γ) w b v).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative w b) (.eqRefl _)).eqTrans (qmul_associative b w v))
  have first' := distance_congr read (qmul_associative w m u).eqSymm (.eqRefl _) (.eqRefl _) first
  have last := distance_mul_left_one hU h.andE₂ (shift_test p N j i t hN hp)
  have last' := distance_congr (qmul_commutative u (qmul w m)) (qmul_commutative u (test p N (succ j) i))
    (.eqRefl _) (.eqRefl _) last
  exact distance_triangle_same _ _ _ _ _ _ hU first' last'

/-- The actual beta-period phase transports the upper test to the
next lower coefficient. The accumulated row error is explicit. -/
theorem beta_coefficient (f g : PTm 2) (p N j x y b E M t : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (h : Γ ⊢[PRAAx] betaRows f g p N x y b E M t) :
    Γ ⊢[PRAAx] distanceBounded (qmul b (coefficient g p N j y)) (coefficient f p N (succ j) x)
      (N*(C*E+M*TerminalVacuumSignedPhaseAdd.budget)) (unit t) := by
  let A := C*E+M*TerminalVacuumSignedPhaseAdd.budget
  let X := pairT b (data p N j y)
  let Y := data p N (succ j) x
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      distanceBounded (inst2 (multiplyBody (body g)) (var 0) (Syn.shift X))
        (inst2 (body f) (var 0) (Syn.shift Y)) (Syn.shift A) (Syn.shift (unit t))) := by
    unfold betaRows at h
    refine .allI (.impI ?_)
    let sh := fun (z : PTm n) => Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh N) :: Γ.map Fm.shift
    have hP : Δ ⊢[PRAAx] le (phasePrecisionFloor (sh t)) (sh p) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor] using hp.shift.wk
    have r : Δ ⊢[PRAAx] betaRow f g (sh p) (sh N) (sh x) (sh y) (sh b) (sh E) (sh M) (sh t) i :=
      h.allOpen.wk.impE Prf.hyp0
    have first := qsum_read_mul_left (body g) (sh b) i (data (sh p) (sh N) (sh j) (sh y))
      (value_at (Γ := Δ) g (sh p) (sh N) (sh j) i (sh y))
    have last := value_at (Γ := Δ) f (sh p) (sh N) (succ (sh j)) i (sh x)
    have core := beta_cell f g (sh p) (sh N) (sh j) (sh x) (sh y) (sh b) (sh E) (sh M) (sh t) i
      (Order.shift_one_le hN).wk hP r
    simpa only [X,Y,A,sh,i,Δ,Syn.shift,subst_data,subst_pairT,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,
      GaussianCoefficientNameBounds.subst_unit,TerminalVacuumSignedPhaseAdd.subst_budget,pw,subst_ap2,PTm.subst_num]
      using distance_congr first.eqSymm last.eqSymm (.eqRefl _) (.eqRefl _) core
  have compiled := qsum_compile_mul_left (Γ := Γ) b (body g) N (data p N j y) (.eqRefl _)
  exact distance_congr compiled.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (qsum_distance_bounded (multiplyBody (body g)) (body f) N X Y A (unit t) (unit_positive t) rows)

#print axioms shift_test
#print axioms beta_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFourierFrequencyShift
