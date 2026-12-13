import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullField
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrimeWordProduct

/-! Read a raw product of two residue vectors in the prescribed
finite field. Neither input needs to be reduced or a decoded word. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 5600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack (packResidueVector pack_residue_vector_lt
  decoded_pack_equal_residues product_vector_congr_residues)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPrimeInverse (primeWordAction)
open HeckeColengthPrimeWordProduct (prime_word_action_polynomial_product)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packet_fields (p D S : PTm n) :
    let P := packet p D S
    Γ ⊢[PRAAx] modulus P ≐ p ⋏ width P ≐ D := by
  have f := raw_packet_tensor_unit_fields (Γ := Γ) (pw p (succ zero)) D (tensor p D) S
  exact .andI (f.andE₁.eqTrans (pw_one p)) f.andE₂.andE₁

private theorem prime_action_repack (p D S X Y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) :
    let P := packet p D S
    let C := tensor p D
    Γ ⊢[PRAAx] packResidueVector p D
      (productVector (modulus P) (productTable P C) (width P) X Y) ≐
      primeWordAction P C p X (packResidueVector p D Y) := by
  intro P C
  let W := packResidueVector p D Y
  let T := productTable P C
  have f : Γ ⊢[PRAAx] modulus P ≐ p ⋏ width P ≐ D := packet_fields p D S
  have a := product_vector_congr_residues p T D X Y X (residueWordVector p D W) hp
    (.allI (.impI (.eqRefl _))) (decoded_pack_equal_residues p D Y hp)
  have l : Γ ⊢[PRAAx] productVector (modulus P) T (width P) X Y ≐
      productVector p T D X Y := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [f.andE₁,.eqRefl T,f.andE₂,.eqRefl X,.eqRefl Y]
  have r : Γ ⊢[PRAAx] productVector (modulus P) T (width P) X (residueWordVector p (width P) W) ≐
      productVector p T D X (residueWordVector p D W) := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3)
      (residueWordVector (var 4) (var 2) (var 5)) : PTm 6)
      with [f.andE₁,.eqRefl T,f.andE₂,.eqRefl X,.eqRefl p,.eqRefl W]
  have prod := l.eqTrans (a.eqTrans r.eqSymm)
  unfold primeWordAction
  ipra_congr (packResidueVector (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,f.andE₂.eqSymm,prod]

/-- The packet product read in base p agrees with multiplication in
the field of the original irreducible search. -/
theorem pack_product (p D S X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    let P := packet p D S
    let C := tensor p D
    Γ ⊢[PRAAx] packResidueVector p D
      (productVector (modulus P) (productTable P C) (width P) X Y) ≐
      WordField.mul p D (firstMonicIrreducibleWord p D)
        (packResidueVector p D X) (packResidueVector p D Y) := by
  let q := pw p (succ zero)
  let W := packResidueVector p D Y
  have pos := le_trans Common.one_le_two hp.andE₁
  have multiple : Γ ⊢[PRAAx] q ≐ p * one := (pw_one p).eqTrans (Common.mul_one_right' p)
  have room : Γ ⊢[PRAAx] le (D+D) (WordField.width D) :=
    le_trans (le_add_right _ D) (WordField.wide D)
  exact (prime_action_repack p D S X Y pos).eqTrans
    (prime_word_action_polynomial_product q p one (WordField.width D) D
      (firstMonicIrreducibleWord p D) S zero X W (big hp) hp.andE₁
      (le_congr (.eqRefl _) (pw_one p).eqSymm (le_refl p)) multiple hD
      (WordField.search_succeeds hp hD) room (pack_residue_vector_lt p D Y pos))

#print axioms packet_fields
#print axioms pack_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
