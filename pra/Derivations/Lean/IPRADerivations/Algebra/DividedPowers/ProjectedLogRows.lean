import IPRADerivations.Algebra.DividedPowers.TranslatedSlope
import IPRADerivations.Algebra.DividedPowers.ProjectedLogSecond
import IPRADerivations.Algebra.FiniteSeries.JetEulerDilation
import IPRADerivations.Algebra.FiniteSeries.DilationWeights

/-! # Slope comparison for a projected logarithm

Above degree two, read the second Euler difference coefficient by coefficient.
The comparison keeps the factor p(j−1) on both sides. No division
by j or j−1 and no basis condition on X is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def projectedLogRow (q p D R S X I y j A : PTm n) :=
  let t := p * pred j
  let C := coeffPower q D R S X (p+one)
  let B := translatedSlopeTarget q p D R S X I y j
  coeffScale q D t (coeffScale q D (inst2 derivativeWeight j p) (coeffMul q D R S C A)) ≐
    coeffScale q D t B
omit [Coefficients] in
ipra_subst projectedLogRow [subst_coeffScale,subst_inst2,subst_coeffMul,subst_coeffPower,
  subst_translatedSlopeTarget,pw]

def projectedLogRows (q p D R S X y d H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶ lt (Syn.shift p) (var 0) ⟶
    projectedLogRow (Syn.shift q) (Syn.shift p) (Syn.shift D) (Syn.shift R) (Syn.shift S)
      (Syn.shift X) (pred (pw (Syn.shift p) two)) (Syn.shift y) (var 0) (entry (Syn.shift H) (var 0)))
omit [Coefficients] in
ipra_subst projectedLogRows [subst_projectedLogRow,subst_entry,pw,Syn.subst_shift,Syn.shift_subst]

variable [ModularCoefficients]

theorem projected_log_row_at (p k D I R S X d a h H j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hI : Γ ⊢[PRAAx] le one I) (hj : Γ ⊢[PRAAx] lt j (succ d)) (high : Γ ⊢[PRAAx] lt two j)
    (eq : let q := pw p k
      let N := succ d
      let L := jetAct q D R S N (coeffPower q D R S X (p+one)) (jetDilation q D N p H)
      let E := jetEuler q D N
      let A := congruencePart q D N I (pred p) (translatedX p k D R S d a)
      Γ ⊢[PRAAx] entry (E (jetAdd q D N (E L) (jetScale q D N (pred q) L))) j ≐
        entry (logSecondTarget q D R S N p X (jetRescale q D R S N X A)) j) :
    Γ ⊢[PRAAx] projectedLogRow (pw p k) p D R S X I (slopeData p k D R S d a h) j (entry H j) := by
  let q := pw p k
  let A := congruencePart q D (succ d) I (pred p) (translatedX p k D R S d a)
  have hj₂ := le_of_lt high
  have left := jet_euler_second_factored q D R S (succ d) p (coeffPower q D R S X (p+one))
    H j _ (le_trans Common.one_le_two hq) hD hj (derivative_weight_mul p j hj₂)
  have right := log_second_target_at q D R S (succ d) p X A j hq hD hR hj₂ hj
  have target := slope_target_high p k D I R S X d a h j hp hq hD hR hI high (Common.le_of_lt_succ hj)
  exact left.eqSymm.eqTrans (eq.eqTrans (right.eqTrans target.eqSymm))

theorem projected_log_row_second (p k D R S X d a h H j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (high : Γ ⊢[PRAAx] lt p j)
    (eq : Γ ⊢[PRAAx] projectedLogSecond p k D R S X d a H) :
    Γ ⊢[PRAAx] projectedLogRow (pw p k) p D R S X (pred (pw p two)) (slopeData p k D R S d a h) j (entry H j) := by
  let I := pred (pw p two)
  have square := le_trans hp.andE₁ (le_base_pw Common.one_le_two)
  have hI : Γ ⊢[PRAAx] le one I :=
    Common.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_two_le square) square)
  exact projected_log_row_at p k D I R S X d a h H j hp hq hD hR hI hj
    (lt_of_le_of_lt hp.andE₁ high) (entry_congr eq (.eqRefl j))

theorem projected_log_rows_second (p k D R S X d a h H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (eq : Γ ⊢[PRAAx] projectedLogSecond p k D R S X d a H) :
    Γ ⊢[PRAAx] projectedLogRows (pw p k) p D R S X (slopeData p k D R S d a h) d H := by
  unfold projectedLogRows
  ipra_enter [hj,high] with [hp,hq,hD,hR,eq] using [subst_prime,pw,subst_slopeData,subst_projectedLogSecond]
  exact projected_log_row_second _ _ _ _ _ _ _ _ _ _ _ hp hq hD hR hj high eq

#print axioms projected_log_row_at
#print axioms projected_log_row_second
#print axioms projected_log_rows_second

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
