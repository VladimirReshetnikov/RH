import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedFourierFold
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterAdditiveGram

/-! The flattened periodized coefficient has the usual signed Fourier
phase at each literal spatial grid point. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSignedPeriodizedRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)
open CharacterAdditiveGram (frequency)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianFourierPeriodization (paired)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFlatMatrixSum (flatBody)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open TwistThetaPeriodizedFourierFold (matrix matrixData matrixRow mode spatial_row_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def reflectedIndex (P t : PTm n) : PTm n := monus (succ (quo t P)*P) (rem t P)
ipra_subst reflectedIndex

def signedResidue (negative : Bool) (P j a : PTm n) : PTm n :=
  if negative then rem (monus P (rem (j*a) P)) P else rem (j*a) P

private theorem root_congr (p P : PTm n) {u v : PTm n} (e : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] rootSample p P u ≐ rootSample p P v := by
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, .eqRefl _, e] using [subst_rootSample]

theorem positive_spatial_mode (p P j t : PTm n) (hP : Γ ⊢[PRAAx] le one P) : Γ ⊢[PRAAx]
    mode p P j (rem t P) ≐ rootSample p P (signedResidue false P j t) := by
  let k := quo t P
  let r := rem t P
  have pos := Common.pos_of_one_le hP
  have split := (div_mod_at (x := t) pos).andE₁
  have e : Γ ⊢[PRAAx] j*t ≐ P*(j*k)+j*r := by unfold k r; ipra_lc 𝔞 j*natEq split
  exact root_congr p P ((congrAp2 remF e (.eqRefl P)).eqTrans (rem_add_mul pos (j*k) (j*r))).eqSymm

theorem negative_spatial_mode (p P j t : PTm n) (hP : Γ ⊢[PRAAx] le one P) : Γ ⊢[PRAAx]
    mode p P j (rem t P) ≐ rootSample p P (signedResidue true P j (reflectedIndex P t)) := by
  let k := quo t P
  let r := rem t P
  let a := reflectedIndex P t
  let o := rem (j*a) P
  let c := monus P o
  let q := quo (j*a) P
  have pos := Common.pos_of_one_le hP
  have hr := (div_mod_at (x := t) pos).andE₂
  have endCap : Γ ⊢[PRAAx] le P (succ k*P) :=
    le_congr (one_mul P) (.eqRefl _) (mul_le_mul_right P (Common.one_le_succ k))
  have ac : Γ ⊢[PRAAx] succ k*P ≐ r+a := eq_add_of_le (le_trans (le_of_lt hr) endCap)
  have d := div_mod_at (x := j*a) pos
  have oc : Γ ⊢[PRAAx] P ≐ o+c := eq_add_of_le (le_of_lt d.andE₂)
  have e : Γ ⊢[PRAAx] j*r+P*succ q ≐ c+P*(j*succ k) := by
    unfold q
    ipra_lc -𝔞 j*natEq ac-natEq d.andE₁+natEq oc
  exact root_congr p P (rem_eq_of_eq pos e)

/-- Each folded row is the sum of the positive and reflected negative
spatial Gaussian observations with their respective phases. -/
theorem signed_row (p q c d P j t : PTm n) (hP : Γ ⊢[PRAAx] le one P) : Γ ⊢[PRAAx]
    inst2 (flatBody matrix) t (pairT P (matrixData p q c d P j)) ≐
      qadd (qmul (weight q t P c d) (rootSample p P (signedResidue false P j t)))
        (qmul (weight q (reflectedIndex P t) P c d) (rootSample p P (signedResidue true P j (reflectedIndex P t)))) := by
  let k := quo t P
  let r := rem t P
  let v := reflectedIndex P t
  let phase := mode p P j r
  let a := weight q (k*P+r) P c d
  let b := weight q v P c d
  have h : Γ ⊢[PRAAx] k*P+r ≐ t := by
    have split := (div_mod_at (x := t) (Common.pos_of_one_le hP)).andE₁
    unfold k r
    ipra_lc -natEq split
  have hw : Γ ⊢[PRAAx] a ≐ weight q t P c d := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [.eqRefl q, h, .eqRefl P, .eqRefl c, .eqRefl d] using [a, subst_weight]
  have lhs : Γ ⊢[PRAAx] matrixRow p q c d P j k r ≐ qadd (qmul a phase) (qmul b phase) :=
    (qmul_add phase a b).eqTrans (qadd_congr (qmul_commutative phase a) (qmul_commutative phase b))
  exact (spatial_row_at p q c d P j t).eqTrans (lhs.eqTrans
    (qadd_congr (qmul_congr hw (positive_spatial_mode p P j t hP))
      (qmul_congr (.eqRefl b) (negative_spatial_mode p P j t hP))))

/-- In the positive branch the paired mode is the absolute difference
of the two retained mode indices. -/
theorem positive_pair_residue (P a b r : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hb : Γ ⊢[PRAAx] le b P) (ordered : Γ ⊢[PRAAx] le b a) : Γ ⊢[PRAAx]
    rem (frequency P a b*r) P ≐ signedResidue false P (monus a b) r := by
  have ha := eq_add_of_le ordered
  have hp := eq_add_of_le hb
  have input : Γ ⊢[PRAAx] frequency P a b*r ≐ P*r+(monus a b)*r := by
    unfold frequency
    ipra_lc 𝔞 r*natEq ha-𝔞 r*natEq hp
  exact (congrAp2 remF input (.eqRefl _)).eqTrans (rem_add_mul (Common.pos_of_one_le hP) r _)

/-- In the negative branch the paired mode is the complementary
residue of the same absolute difference. -/
theorem negative_pair_residue (P a b r : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hb : Γ ⊢[PRAAx] le b P) (ordered : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx]
    rem (frequency P a b*r) P ≐ signedResidue true P (monus b a) r := by
  let j := monus b a
  let v := frequency P a b
  let q := quo (j*r) P
  let w := rem (j*r) P
  let c := monus P w
  have pos := Common.pos_of_one_le hP
  have hj := eq_add_of_le ordered
  have hp := eq_add_of_le hb
  have div := div_mod_at (x := j*r) pos
  have nc : Γ ⊢[PRAAx] P ≐ w+c := eq_add_of_le (le_of_lt div.andE₂)
  have e : Γ ⊢[PRAAx] v*r+P*succ q ≐ c+P*r := by
    unfold v q frequency
    ipra_lc -𝔞 r*natEq hj-𝔞 r*natEq hp-natEq div.andE₁+natEq nc
  exact rem_eq_of_eq pos e

#print axioms signed_row
#print axioms positive_pair_residue
#print axioms negative_pair_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSignedPeriodizedRows
