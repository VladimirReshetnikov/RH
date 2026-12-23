import IPRADerivations.Algebra.FiniteSeries.MonicSubstitutionDerivative
import IPRADerivations.Algebra.FiniteSeries.MonicSequence
import IPRADerivations.Algebra.FiniteSeries.TowerPrescribedPoly

/-! # Reading a weighted trace in a tower given by a monic word

For `X = f(t)` in the packet with relation `f(t)^D − p·u`, the top coordinate
of `(D·f′(t)·B)·(X^(D−1)·Y)` is the trace of multiplication by `B·Y`.
The multiplier is independent of `Y` and the word need not be separable. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open MonicCoefficients (monicMultiplicationTrace)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The fixed multiplier `D·f′(t)·B` for a trace with weight `B`. -/
def towerWordTraceMultiplier (q F R S D a f B : PTm n) :=
  coeffMul q F R S (coeffScale q F D (packedDeriv q F R S (basis q F one) (succ a) f)) B
omit [Coefficients] in
ipra_subst towerWordTraceMultiplier [subst_coeffMul,subst_coeffScale,subst_packedDeriv,subst_basis]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem tower_word_trace (q F N p a g D S u B Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F)
    (size : Γ ⊢[PRAAx] lt (succ F) N) (hD : Γ ⊢[PRAAx] le one D) :
    let f := monicWordSeq p a g N
    let Z := coeffScale q F p (coeffScale q F u (coeffUnit q F zero zero))
    let R := generatorRelation q F (substitutionVector q F N f D Z)
    let X := packedEval q F R S (basis q F one) (succ a) f
    Γ ⊢[PRAAx] entry (coeffMul q F R S (towerWordTraceMultiplier q F R S D a f B)
        (coeffMul q F R S (coeffPower q F R S X (monus D one)) Y)) (pred F) ≐
      monicMultiplicationTrace q F R S (coeffMul q F R S B Y) := by
  intro f Z R X
  have pos := le_trans Common.one_le_two hq
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ pos
  have haF := le_congr (one_mul a) hFD (Common.mul_le_mul hD (le_refl a))
  have haN : Γ ⊢[PRAAx] lt a N := lt_of_le_of_lt haF (le_of_lt size)
  have self := dvd_self' (Common.pos_of_one_le pos)
  have van := scalar_image_vanish q q F N f a pos pos self (monic_word_seq_high_dvd p a g N q)
  have lead : Γ ⊢[PRAAx] rem (entry f a) q ≐ one :=
    (congrAp2 remF (monic_word_seq_top p a g N haN) (.eqRefl q)).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le pos) hq).andE₂
  have top := scalar_image_top q q F R S N f a hq pos self hF1 hR haN lead
  let A := coeffScale q F D (packedDeriv q F R S (basis q F one) (succ a) f)
  let T := coeffPower q F R S X (monus D one)
  have move := (coeff_mul_assoc q F R S A B (coeffMul q F R S T Y) hq hF1 hR).eqTrans
    (mul_pair_congr q F R S (.eqRefl A) (coeff_mul_assoc_swap12 q F R S B T Y hq hF1 hR))
  exact (entry_congr move (.eqRefl (pred F))).eqTrans
    (monic_substitution_trace q F N f D a S p u (coeffMul q F R S B Y) hq hF hFD size hD van top)

#print axioms tower_word_trace

end LeanProofs.IPRA.Algebra.FiniteSeries
