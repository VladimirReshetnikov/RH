import IPRADerivations.Algebra.DividedPowers.OrdinaryMap
import IPRADerivations.Algebra.DividedPowers.TableCoefficientMap
import IPRADerivations.Algebra.DividedPowers.TableScalars
import IPRADerivations.Algebra.FiniteSeries.TowerKernelJet
import IPRADerivations.Algebra.FiniteSeries.TowerResidueHom
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # The kernel of the residue map of a ramified tower, for divided-power tables

`𝒜' = (ℤ/q)[Y]/(f₀(Y)^D − pU₀)` has the parameter `X = f₀(Y)` and the residue
map to `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)`, a coefficient homomorphism
(`tower_residue_hom`) whose kernel is `(X^I)` (`tower_kernel_jet`). The same
holds for the rings built over the two packets:

`tower_table_kernel`: a class of divided-power tables over `𝒜'` whose residue
is zero is the constant `X^I` times the class of the table of cofactors
`towerCofactorJet`. The statement for ordinary truncated series is
`OrdinaryRing.tower_jet_kernel` in `TowerJetKernel`.

The hypotheses are those of `tower_kernel_jet`. The two contexts are built in
the statement from the two relations. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A class of tables over the tower packet with zero residue is `X^I` times a class. -/
theorem tower_table_kernel (p q F G N A D I E a S T U0 V S₂ L Y : PTm n)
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
    coefficientMap c b (composeBody projectBody packedEvalBody) x hom (le_refl L)
        (ofTable c Y) = 0 →
      ofTable c Y = constantTable c (coeffPower q F R S X I) *
        ofTable c (towerCofactorJet p q F R S S₂ N A a I E G V L (reduceTable c Y)
          (jetZero q F L)) := by
  intro R r x X c b hom h
  have posp := le_trans Common.one_le_two hp
  have red : Γ ⊢[PRAAx] jetAct p G r T L (coeffUnit p G r T)
      (jetMap (composeBody projectBody packedEvalBody) L x Y) ≐
      jetAct p G r T L (coeffUnit p G r T) (jetZero p G L) := (of_table_eq b).1 h
  have same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) L x (reduceTable c Y) ≐
      jetMap (composeBody projectBody packedEvalBody) L x (jetZero q F L) :=
    (OrdinaryRing.jet_map_reduce c b (composeBody projectBody packedEvalBody) x hom Y).eqTrans
      (red.eqTrans ((jet_act_zero_series p G r T L _ posp).eqTrans
        (jet_map_zero (composeBody projectBody packedEvalBody) q F R S p G r T x L hom).eqSymm))
  have k := tower_kernel_jet p q F G N A D I E a S T U0 V S₂ L (reduceTable c Y) (jetZero q F L)
    hp hq hd hpred hF hFD size hG hGI hIE haN hAq topq hAp topp hA₂ inv same
  have e := of_table_congr c k
  have l1 : ofTable c (jetAdd q F L (jetZero q F L) (reduceTable c Y)) = ofTable c Y :=
    (of_table_add c _ _).trans ((congrArg (· + ofTable c (reduceTable c Y)) (of_table_zero c)).trans
      ((_root_.zero_add _).trans (of_table_reduced c Y)))
  have l2 := (of_table_add c (jetZero q F L)
    (jetAct q F R S L (coeffPower q F R S X I)
      (towerCofactorJet p q F R S S₂ N A a I E G V L (reduceTable c Y) (jetZero q F L)))).trans
    ((congrArg (· + _) (of_table_zero c)).trans ((_root_.zero_add _).trans (of_table_act c _ _)))
  exact l1.symm.trans (e.trans l2)

#print axioms tower_table_kernel

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
