import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPack
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Additive

/-! Addition commutes with packing the residue coordinates
of the prescribed field. The intermediate vector may be any code
with the required live entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector
  pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector sum_vector_at)
open TerminalJetResidueProducts (addedCoordinates)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem add_digit (p D X Y Z l : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hl : Γ ⊢[PRAAx] lt l D)
    (hz : Γ ⊢[PRAAx] entry Z l ≐ rem (entry X l + entry Y l) p) :
    Γ ⊢[PRAAx] coef p (packResidueVector p D Z) l ≐
      coef p (WordField.plus p D (packResidueVector p D X) (packResidueVector p D Y)) l := by
  let x := packResidueVector p D X
  let y := packResidueVector p D Y
  have pos := Common.pos_of_one_le hp
  have read := (padd_coef p (WordField.width D) x y hp
    (lt_of_lt_of_le hl (WordField.fits D))).eqTrans
    (congrAp2 remF (congrAdd (pack_residue_vector_at p D X l hp hl)
      (pack_residue_vector_at p D Y l hp hl)) (.eqRefl p))
  exact (pack_residue_vector_at p D Z l hp hl).eqTrans
    ((congrAp2 remF hz (.eqRefl p)).eqTrans ((rem_rem' _ pos).eqTrans
      ((rem_add_rems _ _ pos).eqTrans read.eqSymm)))

theorem pack_added (p D X Y Z : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hz : Γ ⊢[PRAAx] addedCoordinates p D X Y Z) :
    Γ ⊢[PRAAx] packResidueVector p D Z ≐
      WordField.plus p D (packResidueVector p D X) (packResidueVector p D Y) := by
  have bound := padd_low hp (pack_residue_vector_lt p D X hp)
    (pack_residue_vector_lt p D Y hp) (WordField.fits D)
  refine word_ext hp (pack_residue_vector_lt p D Z hp) bound ?_
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have hl : Δ ⊢[PRAAx] lt (var 0) (Syn.shift D) := Prf.hyp0
  simpa only [Syn.shift,subst_packResidueVector,WordField.subst_plus] using
    add_digit (Syn.shift p) (Syn.shift D) (Syn.shift X) (Syn.shift Y) (Syn.shift Z)
      (var 0) (Order.shift_one_le hp).wk hl (hz.allOpen.wk.impE hl)

/-- Packing the literal packet sum gives the corresponding field sum. -/
theorem pack_sum (p D S X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    let P := packet p D S
    Γ ⊢[PRAAx] packResidueVector p D (sumVector (modulus P) (width P) X Y) ≐
      WordField.plus p D (packResidueVector p D X) (packResidueVector p D Y) := by
  intro P
  have f : Γ ⊢[PRAAx] modulus P ≐ p ⋏ width P ≐ D := packet_fields p D S
  have conv : Γ ⊢[PRAAx] sumVector (modulus P) (width P) X Y ≐ sumVector p D X Y := by
    ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [f.andE₁,f.andE₂,.eqRefl X,.eqRefl Y]
  ipra_rw [conv] using [subst_packResidueVector]
  refine pack_added p D X Y _ (WordField.pos (WordField.first_valid hp hD)) ?_
  unfold addedCoordinates
  ipra_enter [hl]
  exact sum_vector_at _ _ _ _ _ hl

#print axioms pack_added
#print axioms pack_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
