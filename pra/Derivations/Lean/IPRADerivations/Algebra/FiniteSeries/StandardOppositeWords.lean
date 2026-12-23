import IPRADerivations.Algebra.FiniteSeries.MonicPacketRoots
import IPRADerivations.Algebra.FiniteSeries.StandardOppositeRoot

/-! # Monic words for the two opposite-order lifts

The order root and the inert square root share the degree, relation
and precision used in the lifted multiplication matrices. Reduction
of their digits recovers the prescribed elements of the residue field. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic

open_ipra
open WordPacket
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Algebra.FiniteFields (scalarRoot)
open LeanProofs.IPRA.Algebra.PolynomialWords (primeWordAgreement noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_lt)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open OppositeOrder (order subst_order)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D j k δ : PTm n}

def oppositeRootWord (p D k : PTm n) :=
  packResidueVector (pw p k) (order p D) (oppositeRoot p D k)

def oppositeSquareWord (p D δ k : PTm n) :=
  packResidueVector (pw p k) (order p D) (oppositeSquare p D δ k)

def oppositeSquareInvWord (p D δ k : PTm n) :=
  packResidueVector (pw p k) (order p D) (oppositeSquareInv p D δ k)

ipra_subst oppositeRootWord [subst_packResidueVector,subst_order,subst_oppositeRoot,pw]
ipra_subst oppositeSquareWord [subst_packResidueVector,subst_order,subst_oppositeSquare,pw]
ipra_subst oppositeSquareInvWord [subst_packResidueVector,subst_order,subst_oppositeSquareInv,pw]

theorem opposite_root_word (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D) :
    let q := pw p k
    let d := order p D
    let H := firstMonicIrreducibleWord p d
    let R := residueRelation p q d H
    let Z := oppositeRootWord p D k
    Γ ⊢[PRAAx] lt Z (pw q d) ⋏ primeWordAgreement q p d Z (WordField.orderRoot p d H D) ⋏
      WordField.power q d R Z D ≐ one := by
  intro q d H R Z
  have hd : Γ ⊢[PRAAx] le one d := Common.one_le_succ _
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have h := WordField.first_valid hp hd
  have hz : Γ ⊢[PRAAx] lt (WordField.orderRoot p d H D) (pw p d) := WordField.power_lt h _ _
  have root := opposite_root hp hk hD nd small large
  exact .andI (pack_residue_vector_lt _ _ _ pos)
    (.andI (pack_field_agreement zero (oppositeRoot p D k) _ h pos (Common.dvd_pw p hk)
      hz root.andE₂.andE₂)
      (pack_monic_period hq hd (residue_relation_lt p q d H pos) root.andE₂.andE₁.andE₁))

theorem opposite_square_word (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let q := pw p k
    let d := order p D
    let H := firstMonicIrreducibleWord p d
    let R := residueRelation p q d H
    let B := oppositeSquareWord p D δ k
    let T := oppositeSquareInvWord p D δ k
    Γ ⊢[PRAAx] lt B (pw q d) ⋏ primeWordAgreement q p d B (scalarRoot p d H (rem (pred p * δ) p)) ⋏
      lt T (pw q d) ⋏ WordField.mul q d R B B ≐ rem (pred q * δ) q ⋏ WordField.mul q d R B T ≐ one := by
  intro q d H R B T
  have hd : Γ ⊢[PRAAx] le one d := Common.one_le_succ _
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have h := WordField.first_valid hp hd
  have hR := residue_relation_lt p q d H pos
  have hb : Γ ⊢[PRAAx] lt (scalarRoot p d H (rem (pred p * δ) p)) (pw p d) := WordField.bound h _ _
  have pair := (opposite_pair hp hk hD nd small large miss).andE₂.andE₂.andE₂
  exact .andI (pack_residue_vector_lt _ _ _ pos)
    (.andI (pack_field_agreement zero (oppositeSquare p D δ k) _ h pos (Common.dvd_pw p hk)
      hb pair.andE₂.andE₂)
      (.andI (pack_residue_vector_lt _ _ _ pos)
        (.andI (pack_monic_square hq hd hR pair.andE₁) (pack_monic_inverse hq hd hR pair.andE₂.andE₁))))

#print axioms opposite_root_word
#print axioms opposite_square_word

end LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
