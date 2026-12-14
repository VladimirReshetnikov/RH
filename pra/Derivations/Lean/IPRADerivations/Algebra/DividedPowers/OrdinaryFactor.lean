import IPRADerivations.Algebra.DividedPowers.OrdinaryRescale
import IPRADerivations.Algebra.DividedPowers.OrdinaryPoint

/-! # Exact equality of codes for a rescaled product

After the extra rescaling, both the output and the factor are
already reduced. The power of the series also absorbs the unit,
so equality descends to the actual tables used by the program. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] (c : TableContext Γ)

theorem rescale_factor_exact (z X k T P : PTm n)
    (hT : ofJet c (jetRescale c.q c.F c.R c.S c.N z T) =
      ofJet c (jetPower c.q c.F c.R c.S c.N T k) * ofJet c P) :
    let D := jetRescale c.q c.F c.R c.S c.N
    let pow := jetPower c.q c.F c.R c.S c.N
    Γ ⊢[PRAAx] D z (D X T) ≐ jetMul c.q c.F c.R c.S c.N (pow (D X T) k) (D X P) := by
  intro D pow
  refine of_jet_exact c (reduce_rescale c z (D X T)) ?_ (rescale_factor c z X k T P hT)
  refine (reduce_jet_mul c _ _).eqTrans (jet_mul_congr _ _ _ _ _ ?_ (reduce_rescale c X P))
  exact (jet_const_mul _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm.eqTrans
    (jet_power_unit _ _ _ _ _ _ _ c.hq c.hF c.hR)

theorem polynomial_factor_exact (z X k d T A G Y P : PTm n)
    (hT : ofJet c (jetRescale c.q c.F c.R c.S c.N z T) =
      ofJet c (jetPower c.q c.F c.R c.S c.N T k) * ofJet c G *
        ofJet c (evalJet c.q c.F c.R c.S d c.N Y P))
    (hA : ofJet c G * ofJet c (jetRescale c.q c.F c.R c.S c.N z A) =
      ofJet c (jetPower c.q c.F c.R c.S c.N A k)) :
    let D := jetRescale c.q c.F c.R c.S c.N
    let mul := jetMul c.q c.F c.R c.S c.N
    let S := D X (mul T A)
    Γ ⊢[PRAAx] D z S ≐ mul (jetPower c.q c.F c.R c.S c.N S k)
      (evalJet c.q c.F c.R c.S d c.N (D X Y) P) := by
  refine (rescale_factor_exact c z X k _ _ (correct_rescale c z k T A G _ hT hA)).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_rescale_eval _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR)

#print axioms rescale_factor_exact
#print axioms polynomial_factor_exact

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
