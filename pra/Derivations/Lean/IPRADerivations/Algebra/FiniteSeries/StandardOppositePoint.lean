import IPRADerivations.Algebra.FiniteSeries.StandardOppositeWords
import IPRADerivations.Algebra.FiniteSeries.CoprimePowers
import IPRADerivations.Algebra.FiniteFields.Words.UnitPowerVector

/-! # The lifted root at a reduced-residue label

Use the same exponent in the coefficient algebra and the packed word
matrix. At every positive precision the labelled root is separated over
the entire conductor, including when the conductor is composite. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt subst_residueRelation)
open LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers (point)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicResidueRepack (packResidueVector)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open OppositeOrder (order subst_order)
open ReducedResidues (label subst_label unit_label)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D j k i : PTm n}

def oppositeRelation (p D k : PTm n) :=
  let d := order p D
  residueRelation p (pw p k) d (firstMonicIrreducibleWord p d)

def oppositePoint (p D k i : PTm n) :=
  coeffPower (pw p k) (order p D) (oppositeRelation p D k) zero (oppositeRoot p D k) (label D i)

ipra_subst oppositeRelation [subst_residueRelation,subst_order,subst_firstMonicIrreducibleWord,pw]
ipra_subst oppositePoint [subst_coeffPower,subst_order,subst_oppositeRelation,subst_oppositeRoot,
  subst_label,pw]

theorem opposite_relation_lt (D k : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (oppositeRelation p D k) (pw (pw p k) (order p D)) :=
  residue_relation_lt _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp) k)

theorem opposite_point_word (D i : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] packResidueVector (pw p k) (order p D) (oppositePoint p D k i) ≐
      point (pw p k) (order p D) (oppositeRelation p D k) (oppositeRootWord p D k) D i :=
  WordPacket.pack_monic_power zero _ _ (le_trans hp (le_base_pw hk))
    (Common.one_le_succ _) (opposite_relation_lt D k hp)

theorem opposite_point_separated (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (hi : Γ ⊢[PRAAx] lt i (phi D)) :
    Γ ⊢[PRAAx] separatedPowers (pw p k) (order p D) (oppositeRelation p D k) zero
      (oppositePoint p D k i) D :=
  separated_powers_of_coprime (le_trans hp.andE₁ (le_base_pw hk)) (Common.one_le_succ _)
    (opposite_relation_lt D k hp.andE₁) hD (opposite_root hp hk hD nd small large).andE₂.andE₁
    (Gcd.coprime_symm (unit_label D i hD hi))

#print axioms opposite_relation_lt
#print axioms opposite_point_word
#print axioms opposite_point_separated

end LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
