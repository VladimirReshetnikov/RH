import IPRADerivations.Algebra.DividedPowers.OrdinaryRing
import IPRADerivations.Algebra.DividedPowers.TableRescale
import IPRADerivations.Algebra.FiniteSeries.ProductFactors
import IPRADerivations.Algebra.FiniteSeries.RescaleIteration
import IPRADerivations.Algebra.FiniteSeries.RescaleProducts

/-! # Rescaling and powers of ordinary jets

Linear substitution descends to the ordinary jet ring and preserves
the powers computed by the internal exponentiation program. A factor
in a rescaling identity can thus be absorbed by a correction to the
series, and the identity is stable under another linear substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable (c : TableContext Γ)

theorem of_jet_power_mul (T A k : PTm n) :
    let pow := jetPower c.q c.F c.R c.S c.N
    ofJet c (pow (jetMul c.q c.F c.R c.S c.N T A) k) =
      ofJet c (pow T k) * ofJet c (pow A k) :=
  of_jet_congr c (jet_power_mul _ _ _ _ _ _ _ _ c.hq c.hF c.hR)

theorem of_jet_rescale_mul (z T A : PTm n) :
    let D := jetRescale c.q c.F c.R c.S c.N z
    ofJet c (D (jetMul c.q c.F c.R c.S c.N T A)) = ofJet c (D T) * ofJet c (D A) :=
  of_jet_congr c (jet_rescale_mul _ _ _ _ _ _ _ _ c.hq c.hF c.hR)

theorem of_jet_rescale_comm (z X T : PTm n) :
    let D := jetRescale c.q c.F c.R c.S c.N
    ofJet c (D z (D X T)) = ofJet c (D X (D z T)) := by
  dsimp only
  rw [← of_jet_congr c (jet_rescale_comp _ _ _ _ _ z X T c.hq c.hF c.hR),
    ← of_jet_congr c (jet_rescale_comp _ _ _ _ _ X z T c.hq c.hF c.hR)]
  exact of_jet_congr c (jet_rescale_congr _ _ _ _ _
    (coeff_mul_comm _ _ _ _ _ _ (table_modulus_pos c) c.hF) (.eqRefl _))

variable [ModularCoefficients]

def jetRescaleHom (X : PTm n) : Jet c →+* Jet c where
  toFun a := ⟨TableRing.rescaleHom c X a.val⟩
  map_zero' := congrArg Jet.mk (map_zero (TableRing.rescaleHom c X))
  map_one' := congrArg Jet.mk (map_one (TableRing.rescaleHom c X))
  map_add' a b := congrArg Jet.mk (map_add (TableRing.rescaleHom c X) a.val b.val)
  map_mul' a b := by
    induction a using jet_ind c
    induction b using jet_ind c
    exact of_jet_rescale_mul c X _ _

theorem rescale_jet (X T : PTm n) :
    jetRescaleHom c X (ofJet c T) = ofJet c (jetRescale c.q c.F c.R c.S c.N X T) := rfl

theorem rescale_jet_power (X T k : PTm n) :
    let pow := jetPower c.q c.F c.R c.S c.N
    jetRescaleHom c X (ofJet c (pow T k)) =
      ofJet c (pow (jetRescale c.q c.F c.R c.S c.N X T) k) :=
  of_jet_congr c (jet_rescale_power _ _ _ _ _ _ _ _ c.hq c.hF c.hR)

theorem rescale_jet_eval (X d T P : PTm n) :
    let eval := evalJet c.q c.F c.R c.S d c.N
    jetRescaleHom c X (ofJet c (eval T P)) =
      ofJet c (eval (jetRescale c.q c.F c.R c.S c.N X T) P) :=
  of_jet_congr c (jet_rescale_eval _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR)

theorem correct_rescale (z k T A G P : PTm n)
    (hT : ofJet c (jetRescale c.q c.F c.R c.S c.N z T) =
      ofJet c (jetPower c.q c.F c.R c.S c.N T k) * ofJet c G * ofJet c P)
    (hA : ofJet c G * ofJet c (jetRescale c.q c.F c.R c.S c.N z A) =
      ofJet c (jetPower c.q c.F c.R c.S c.N A k)) :
    let U := jetMul c.q c.F c.R c.S c.N T A
    ofJet c (jetRescale c.q c.F c.R c.S c.N z U) =
      ofJet c (jetPower c.q c.F c.R c.S c.N U k) * ofJet c P := by
  dsimp only
  rw [of_jet_rescale_mul, of_jet_power_mul, hT, ← hA]
  ring

theorem rescale_factor (z X k T P : PTm n)
    (hT : ofJet c (jetRescale c.q c.F c.R c.S c.N z T) =
      ofJet c (jetPower c.q c.F c.R c.S c.N T k) * ofJet c P) :
    let D := jetRescale c.q c.F c.R c.S c.N
    ofJet c (D z (D X T)) = ofJet c (jetPower c.q c.F c.R c.S c.N (D X T) k) * ofJet c (D X P) := by
  have h := congrArg (jetRescaleHom c X) hT
  rw [rescale_jet, map_mul, rescale_jet_power, rescale_jet] at h
  exact (of_jet_rescale_comm c z X T).trans h

#print axioms of_jet_power_mul
#print axioms of_jet_rescale_mul
#print axioms of_jet_rescale_comm
#print axioms rescale_jet
#print axioms rescale_jet_power
#print axioms rescale_jet_eval
#print axioms correct_rescale
#print axioms rescale_factor

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
