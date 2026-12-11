import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodizationContinuity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaSignedPeriodizedRows

/-! The literal even finite periodization has equal positive and
negative Fourier coefficients, by reflecting its nonzero addresses. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPeriodizedModeReflection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq)
open CharacterAdditiveGram (frequency subst_frequency)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianFourierPeriodizationContinuity (period_reflect)
open GaussianRationalFiniteSum (sum sum_index_congr sum_shift_first)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open TwistThetaPeriodizedFourierFold (coefficient coefficientBody data subst_data coefficient_row_at mode)
open TwistThetaSignedPeriodizedRows (positive_pair_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem root_congr (p P : PTm n) {a b : PTm n} (eq : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] rootSample p P a ≐ rootSample p P b := by
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, .eqRefl _, eq] using [subst_rootSample]

private theorem mode_reflect (p P j r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] le j P) (hr : Γ ⊢[PRAAx] le r P) :
    Γ ⊢[PRAAx] mode p P (monus P j) r ≐ mode p P j (monus P r) := by
  have complementJ := eq_add_of_le hj
  have complementR := eq_add_of_le hr
  have balanced : Γ ⊢[PRAAx] (monus P j)*r+P*j ≐ j*monus P r+P*r := by
    ipra_lc -𝔞 r*natEq complementJ+𝔞 j*natEq complementR
  exact root_congr p P (rem_eq_of_eq (Common.pos_of_one_le hP) balanced)

private theorem row_reflect (p q c d P j K r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] le j P) (hr : Γ ⊢[PRAAx] le r P) :
    Γ ⊢[PRAAx] inst2 coefficientBody r (data p q c d P (monus P j) K) ≐
      inst2 coefficientBody (monus P r) (data p q c d P j K) :=
  (coefficient_row_at p q c d P (monus P j) K r).eqTrans
    ((qmul_congr (mode_reflect p P j r hP hj hr) (period_reflect q c d P K r hr).eqSymm).eqTrans
      (coefficient_row_at p q c d P j K (monus P r)).eqSymm)

private theorem zero_modes (p q c d P j k K : PTm n) :
    Γ ⊢[PRAAx] inst2 coefficientBody zero (data p q c d P j K) ≐
      inst2 coefficientBody zero (data p q c d P k K) := by
  have phase := root_congr (Γ := Γ) p P (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] j*zero ≐ k*zero) (.eqRefl P))
  exact (coefficient_row_at p q c d P j K zero).eqTrans
    ((qmul_congr phase (.eqRefl _)).eqTrans (coefficient_row_at p q c d P k K zero).eqSymm)

private theorem reflected_tail (p q c d P j K N : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] le j P) (index : Γ ⊢[PRAAx] P ≐ succ N) :
    let f := shiftBody coefficientBody
    let y := data p q c d P j K
    Γ ⊢[PRAAx] sum f N (data p q c d P (monus P j) K) ≐
      sum (reverseBody f) N (GaussianRationalFiniteSumReversal.data N y) := by
  intro f y
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hi] with [hP, hj, index] using [y, Syn.shift, subst_data,
    GaussianRationalFiniteSumReversal.subst_data, PTm.subst_monus]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let z := data (sh p) (sh q) (sh c) (sh d) (sh P) (sh j) (sh K)
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  have hiP : Δ ⊢[PRAAx] le (succ i) (sh P) :=
    le_congr (.eqRefl _) index.eqSymm (Order.succ_le_succ (le_of_lt hi))
  have flip : Δ ⊢[PRAAx] monus (sh P) (succ i) ≐ succ (monus (sh N) (succ i)) :=
    (congrMonus index (.eqRefl _)).eqTrans ((succ_monus_succ (sh N) i).eqTrans (Common.monus_succ_of_lt hi))
  have left := row_reflect (sh p) (sh q) (sh c) (sh d) (sh P) (sh j) (sh K) (succ i) hP hj hiP
  have right : Δ ⊢[PRAAx] inst2 (reverseBody f) i (GaussianRationalFiniteSumReversal.data (sh N) z) ≐
      inst2 coefficientBody (succ (monus (sh N) (succ i))) z := by
    simpa only [f, inst2_shiftBody] using reverse_body_at (Γ := Δ) f i (sh N) z
  simpa only [f, z, sh, i, Syn.shift, inst2_shiftBody] using
    left.eqTrans ((congrInst2 coefficientBody flip (.eqRefl z)).eqTrans right.eqSymm)

/-- Negative frequencies read the same exact coefficient as the
positive frequencies for this literal even finite periodization. -/
theorem complement_coefficient (p q c d P j K : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] le j P) :
    Γ ⊢[PRAAx] coefficient p q c d P (monus P j) K ≐ coefficient p q c d P j K := by
  unfold coefficient
  apply qmul_congr (.eqRefl _)
  let N := pred P
  let x := data p q c d P (monus P j) K
  let y := data p q c d P j K
  have index : Γ ⊢[PRAAx] P ≐ succ N := Common.pos_of_one_le hP
  have first := sum_shift_first (Γ := Γ) coefficientBody N x
  have last := sum_shift_first (Γ := Γ) coefficientBody N y
  have tail := (reflected_tail p q c d P j K N hP hj index).eqTrans (sum_reverse (shiftBody coefficientBody) N y)
  exact (sum_index_congr coefficientBody index (.eqRefl x)).eqTrans
    (first.eqTrans ((qadd_congr (zero_modes p q c d P (monus P j) j K) tail).eqTrans
      (last.eqSymm.eqTrans (sum_index_congr coefficientBody index.eqSymm (.eqRefl y)))))

theorem positive_pair_coefficient (p q c d P a b K : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hb : Γ ⊢[PRAAx] le b P) (ordered : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] coefficient p q c d P (frequency P a b) K ≐ coefficient p q c d P (monus a b) K := by
  unfold coefficient
  apply qmul_congr (.eqRefl _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_live] with [hP, hb, ordered] using [Syn.shift, subst_data, subst_frequency, PTm.subst_monus]
  let sh (u : PTm n) := Syn.shift u
  let r : PTm (n+1) := var 0
  have entry := positive_pair_residue (sh P) (sh a) (sh b) r hP hb ordered
  exact (coefficient_row_at (sh p) (sh q) (sh c) (sh d) (sh P) (frequency (sh P) (sh a) (sh b)) (sh K) r).eqTrans
    ((qmul_congr (root_congr (sh p) (sh P) entry) (.eqRefl _)).eqTrans
      (coefficient_row_at (sh p) (sh q) (sh c) (sh d) (sh P) (monus (sh a) (sh b)) (sh K) r).eqSymm)

theorem negative_pair_coefficient (p q c d P a b K : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hb : Γ ⊢[PRAAx] le b P) (ordered : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] coefficient p q c d P (frequency P a b) K ≐ coefficient p q c d P (monus b a) K := by
  let j := monus b a
  have hj : Γ ⊢[PRAAx] le j P := le_trans (GaussianMonicResidualRadius.monus_le_left b a) hb
  have code : Γ ⊢[PRAAx] frequency P a b ≐ monus P j := by
    apply (Common.monus_of_eq (a := P) (b := j) (d := frequency P a b) ?_).eqSymm
    have splitB := eq_add_of_le (Γ := Γ) hb
    have splitA := eq_add_of_le (Γ := Γ) ordered
    unfold frequency j
    ipra_lc natEq splitB+natEq splitA
  have read : Γ ⊢[PRAAx] coefficient p q c d P (frequency P a b) K ≐ coefficient p q c d P (monus P j) K := by
    ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [.eqRefl p, .eqRefl q, .eqRefl c, .eqRefl d, .eqRefl P, code, .eqRefl K]
      using [coefficient, subst_data]
  exact read.eqTrans (complement_coefficient p q c d P j K hP hj)

#print axioms complement_coefficient
#print axioms positive_pair_coefficient
#print axioms negative_pair_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPeriodizedModeReflection
