import IPRADerivations.Algebra.DividedPowers.TowerTableKernel
import IPRADerivations.Algebra.DividedPowers.OrdinaryConstants

/-! # The kernel of the residue map of a ramified tower, for ordinary series

The counterpart of `TableRing.tower_table_kernel` for the ring `Jet c` of
ordinary truncated series over the tower packet: a class of series whose
residue is zero is the constant `X^I` times the class of the series of
cofactors (`tower_jet_kernel`). The two rings have the same classes of
tables, and the product by a constant is the same in both. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A class of ordinary series over the tower packet with zero residue is `X^I` times a class. -/
theorem tower_jet_kernel (p q F G N A D I E a S T U0 V S₂ L Y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (haN : Γ ⊢[PRAAx] le (succ a) N)
    (hAq : Γ ⊢[PRAAx] jetVanishAbove q F N (scalarImage q F N A) a)
    (topq : Γ ⊢[PRAAx] entry (scalarImage q F N A) a ≐ basis q F zero)
    (hAp : Γ ⊢[PRAAx] jetVanishAbove p G N (scalarImage p G N A) a)
    (topp : Γ ⊢[PRAAx] entry (scalarImage p G N A) a ≐ basis p G zero)
    (hA₂ : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N A) a)
    (inv : Γ ⊢[PRAAx] coeffMul q F
      (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S) :
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let r := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let x := pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)
    let X := packedEval q F R S (basis q F one) (succ a) A
    let c : TableContext Γ := ⟨q, F, R, S, L, hq, le_trans Common.one_le_two hF,
      generator_relation_lt q F _ (le_trans Common.one_le_two hq)⟩
    let b : TableContext Γ := ⟨p, G, r, T, L, hp, le_trans Common.one_le_two hG,
      generator_relation_lt p G _ (le_trans Common.one_le_two hp)⟩
    let hom := tower_residue_hom p q F G N A D I E a S T T U0 hp hq hd hpred hF hFD size hG hGI
      hIE hAp topp
    jetMapHom c b (composeBody projectBody packedEvalBody) x hom (ofJet c Y) = 0 →
      ofJet c Y = constant c (coeffPower q F R S X I) *
        ofJet c (towerCofactorJet p q F R S S₂ N A a I E G V L (reduceTable c Y)
          (jetZero q F L)) := by
  intro R r x X c b hom h
  have ht := TableRing.tower_table_kernel p q F G N A D I E a S T U0 V S₂ L Y
    hp hq hd hpred hF hFD size hG hGI hIE haN hAq topq hAp topp hA₂ inv (congrArg Jet.val h)
  exact (congrArg Jet.mk (ht.trans (TableRing.of_table_act c _ _).symm)).trans (of_jet_act c _ _)

#print axioms tower_jet_kernel

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
