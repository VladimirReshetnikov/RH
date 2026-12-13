import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFourierFrequencyShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCyclicFourierShift
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCyclicCharacter
import IPRADerivations.Core.EvalTactics

/-! Removing the half-frequency converts the antiperiodic theta
samples to the ordinary cyclic Fourier packet consumed by Fejér
synthesis. The residue label has the sign used by the literal kernel. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFourierDephase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder quotient euclidean subst_remainder)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRiemannRefinement (weight weight_bound)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open QSumTactics (qsum_distance_bounded)
open RetainedCyclicCharacter (scaled_remainder)
open TerminalVacuumJacobiFourierFrequencyShift (turn subst_turn)
open TerminalVacuumSignedPhaseAdd (phase_product remainder_nat)
open TerminalVacuumSignedPhaseMod (phase_congr)
open TwistThetaPeriodizedFourierFold (mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def halfIndex (i : PTm n) : ZT n := -(ZT.ofNat i)
def index (j : ZT n) (i : PTm n) := -((ZT.ofNat two*j+ZT.ofNat one)*ZT.ofNat i)
def label (N : PTm n) (j : ZT n) := remainder (-j) N
def halfPhase (p N i : PTm n) := turn p N (halfIndex i)
def test (p N : PTm n) (j : ZT n) (i : PTm n) := turn p N (index j i)

ipra_subst halfIndex [ZT.subst_neg,ZT.subst_ofNat]
ipra_subst index [ZT.subst_neg,ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
ipra_subst label [subst_remainder,ZT.subst_neg]
ipra_subst halfPhase
ipra_subst test

private theorem mode_lift (p N r i : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] turn p N (ZT.ofNat (two*(r*i))) ≐ mode p N r i := by
  have h := Common.one_le_mul two N Common.one_le_two hN
  have swap : Γ ⊢[PRAAx] rem (two*(r*i)) (two*N) ≐ rem (two*(r*i)) (N*two) :=
    congrAp2 remF (.eqRefl _) (mul_comm two N)
  have same := (remainder_nat (two*N) (two*(r*i)) h).eqTrans
    (swap.eqTrans (scaled_remainder N two (r*i) hN Common.one_le_two))
  have read : Γ ⊢[PRAAx] turn p N (ZT.ofNat (two*(r*i))) ≐ rootSample p (two*N) (two*rem (r*i) N) := by
    unfold turn
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,.eqRefl _,same]
      using [subst_rootSample]
  exact read.eqTrans (rootSample_scale_order p N (rem (r*i) N) two hN Common.one_le_two)

/-- Dephasing by the negative half-frequency turns the cyclic
positive test at label (-j mod N) into the original negative
half-integer test at j+1/2. -/
theorem test_comparison (p N i t : PTm n) (j : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (mode p N (label N j) i) (halfPhase p N i))
      (test p N j i) TerminalVacuumSignedPhaseAdd.budget (unit t) := by
  let P := two*N
  let r := label N j
  let a := ZT.ofNat (two*(r*i))
  let b := halfIndex i
  let q := quotient (-j) N
  let k := -q*ZT.ofNat i
  have hP := Common.one_le_mul two N Common.one_le_two hN
  have e := ZT.toZ_eq (euclidean (-j) N hN).andE₁
  have turns : Γ ⊢[PRAAx] ZT.eq (a+b-index j i) (ZT.ofNat P*k) := by
    ipra_lc [a,b,k,r,q,P,label,index,halfIndex] -2*𝔞 i*e
  exact distance_congr (qmul_congr (mode_lift p N r i hN) (.eqRefl _))
    (phase_congr p P (a+b) (index j i) k hP turns) (.eqRefl _) (.eqRefl _)
    (phase_product p P t a b hP hp)

def dephaseData (p N x : PTm n) := pairT (pairT p N) x
def dephaseBody (f : PTm 2) : PTm 2 :=
  qmul (halfPhase (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0))
    (inst2 f (var 0) (sndT (var 1)))

ipra_subst dephaseData

theorem dephase_at (f : PTm 2) (p N i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (dephaseBody f) i (dephaseData p N x) ≐ qmul (halfPhase p N i) (inst2 f i x) := by
  let X := dephaseData p N x
  change Γ ⊢[PRAAx] Syn.subst ![i,X] (dephaseBody f) ≐ _
  simp only [dephaseBody,GaussianRationalHorner.subst_qmul,subst_halfPhase,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  refine qmul_congr ?_ (congrInst2 f (.eqRefl i) (snd_pair _ _))
  ipra_congr (halfPhase (var 0) (var 1) (var 2) : PTm 3)
    with [(by ipra_pair_simp using [X,dephaseData]),(by ipra_pair_simp using [X,dephaseData]),.eqRefl i]
    using [subst_halfPhase]

def signedData (p N : PTm n) (j : ZT n) (x : PTm n) := pairT (pairT p N) (pairT (pairT j.pos j.neg) x)
def signedValue (f : PTm 2) (p N i x : PTm n) (j : ZT n) := qmul (test p N j i) (inst2 f i x)
def signedBody (f : PTm 2) : PTm 2 :=
  let z := fstT (sndT (var 1))
  signedValue f (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) (sndT (sndT (var 1)))
    ⟨fstT z,sndT z⟩
def signedCoefficient (f : PTm 2) (p N : PTm n) (j : ZT n) (x : PTm n) :=
  qmul (weight one one N) (sum (signedBody f) N (signedData p N j x))

@[simp] theorem subst_signedData {m : ℕ} (σ : Fin n → PTm m) (p N : PTm n) (j : ZT n) (x : PTm n) :
    Syn.subst σ (signedData p N j x) = signedData (Syn.subst σ p) (Syn.subst σ N) (j.subst σ) (Syn.subst σ x) := by
  simp only [signedData,subst_pairT,ZT.subst]
ipra_subst signedValue

theorem signed_at (f : PTm 2) (p N i x : PTm n) (j : ZT n) :
    Γ ⊢[PRAAx] inst2 (signedBody f) i (signedData p N j x) ≐ signedValue f p N i x j := by
  let X := signedData p N j x
  change Γ ⊢[PRAAx] Syn.subst ![i,X] (signedBody f) ≐ _
  simp only [signedBody,subst_signedValue,ZT.subst,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (signedValue f (var 0) (var 1) (var 2) (var 3) ⟨var 4,var 5⟩ : PTm 6)
    with [(by ipra_pair_simp using [X,signedData]),(by ipra_pair_simp using [X,signedData]),.eqRefl i,
      (by ipra_pair_simp using [X,signedData]),(by ipra_pair_simp using [X,signedData]),
      (by ipra_pair_simp using [X,signedData])] using [subst_signedValue,ZT.subst]

private theorem row_compare (f : PTm 2) (p N s M i x : PTm n) (j : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (cap : Γ ⊢[PRAAx] GaussianRationalMetric.bounded (inst2 f i x) M one) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (TwistThetaCyclicFourierShift.body (dephaseBody f)) i (TwistThetaCyclicFourierShift.data p N (label N j) (dephaseData p N x)))
      (inst2 (signedBody f) i (signedData p N j x)) (M*TerminalVacuumSignedPhaseAdd.budget) (unit s) := by
  let A := mode p N (label N j) i
  let B := halfPhase p N i
  let z := inst2 f i x
  let X := dephaseData p N x
  have raw := distance_mul_left_one (unit_positive s) cap (test_comparison p N i s j hN hp)
  have lhs := (TwistThetaCyclicFourierShift.row_at (Γ := Γ) (dephaseBody f) p N (label N j) X i).eqTrans
    (qmul_congr (.eqRefl A) (dephase_at f p N i x))
  have read := (qmul_commutative (Γ := Γ) z (qmul A B)).eqTrans (qmul_associative A B z)
  have rhs := signed_at (Γ := Γ) f p N i x j
  exact distance_congr (read.eqTrans lhs.eqSymm) ((qmul_commutative z (test p N j i)).eqTrans rhs.eqSymm)
    (.eqRefl _) (.eqRefl _) raw

/-- The same normalized sampled Fourier coefficient can be read
with the original half-integer test or on the dephased periodic grid. -/
theorem coefficient_transport (f : PTm 2) (p N s M x : PTm n) (j : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (caps : Γ ⊢[PRAAx] summandsBounded f N x M one) :
    Γ ⊢[PRAAx] distanceBounded
      (TwistThetaCyclicFourierShift.coefficient (dephaseBody f) p N (label N j) (dephaseData p N x))
      (signedCoefficient f p N j x) (M*TerminalVacuumSignedPhaseAdd.budget) (unit s) := by
  let g := TwistThetaCyclicFourierShift.body (dephaseBody f)
  let X := TwistThetaCyclicFourierShift.data p N (label N j) (dephaseData p N x)
  let Y := signedData p N j x
  let A := M*TerminalVacuumSignedPhaseAdd.budget
  have hU := unit_positive (Γ := Γ) s
  have near : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      distanceBounded (inst2 g (var 0) (Syn.shift X)) (inst2 (signedBody f) (var 0) (Syn.shift Y))
        (Syn.shift A) (Syn.shift (unit s))) := by
    ipra_enter [hi] with [hN,hp,caps] using [X,Y,A,Syn.shift,TwistThetaCyclicFourierShift.subst_data,subst_label,
      subst_dephaseData,subst_signedData,subst_unit,subst_phasePrecisionFloor,subst_summandsBounded,
      TerminalVacuumSignedPhaseAdd.subst_budget,PTm.subst_mul]
    ipra_scope i sh Δ
    let w := j.subst (fun i => var i.succ)
    exact row_compare f (sh p) (sh N) (sh s) (sh M) i (sh x) w hN hp
      (summand_bound_at f (sh N) (sh x) (sh M) one i caps hi)
  have folded := qsum_distance_bounded g (signedBody f) N X Y A (unit s) hU near
  have hW := GaussianRationalHorner.positive_product (Γ := Γ) one N (le_refl one) hN
  exact distance_radius_mono _ _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ hW hU) hU
    (le_of_eq_add (d := zero) (by unfold A; ipra_ring))
    (distance_mul_left hW hU (weight_bound one one N (le_refl one) hN) folded)

#print axioms test_comparison
#print axioms coefficient_transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFourierDephase
