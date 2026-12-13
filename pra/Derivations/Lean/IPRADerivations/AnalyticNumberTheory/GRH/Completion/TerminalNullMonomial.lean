import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackInverse
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitDigits

/-! A basis cell in the lifted algebra represents a single power of the
generator. Below the degree of the prescribed relation multiplication
just adds exponents, with equality of the complete sequence codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open HeckeColengthMonicResidueReadback (monic_basis_product_vector)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicUnitDigits (monic_raw_unit_digit_at)
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthMonicWordMultiplication (reduced_word_product_basis)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_congr packed_vectors_eq_of_entries)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The coordinate vector is obtained by decoding a single base power. -/
theorem monomial_decode (q F a : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] coordinateVector F a ≐ residueWordVector q F (pw q a) := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_coordinateVector,residueWordVector,subst_digitRows]
  ipra_scope l sh Δ shifting [q,F,a]
  exact (coordinate_vector_at F' a' l hl).eqTrans
    ((residue_word_vector_at q' F' (pw q' a') l hl).eqTrans (power_digit q' a' l hq)).eqSymm

private theorem monomial_product (P W a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two (modulus P))
    (hW : Γ ⊢[PRAAx] lt W (pw (modulus P) (width P)))
    (hab : Γ ⊢[PRAAx] lt (a+b) (width P)) :
    let q := modulus P
    let F := width P
    let T := productTable P (monicProductWord q F W)
    Γ ⊢[PRAAx] productVector q T F (coordinateVector F a) (coordinateVector F b) ≐
      coordinateVector F (a+b) := by
  intro q F T
  have ha := lt_of_le_of_lt (le_add_right a b) hab
  have hb := lt_of_le_of_lt (le_add_left b a) hab
  have hF := le_trans (Common.one_le_succ (a+b)) hab
  have low := (reduced_word_product_basis q (F+F) F W a b hq hW (le_refl _) ha hb).eqTrans
    (rem_of_low q F F W (pw q (a+b)) hq hW (pw_lt_exp hq hab))
  refine (product_congr q T F (monomial_decode q F a hq) (monomial_decode q F b hq)).eqTrans ?_
  refine (monic_basis_product_vector P (F+F) W a b hq hF hW (le_refl _) ha hb).eqTrans ?_
  refine .eqTrans ?_ (monomial_decode q F (a+b) hq).eqSymm
  ipra_congr (residueWordVector (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl q,.eqRefl F,low]

theorem lift_mul_monomial (p F S H a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hab : Γ ⊢[PRAAx] lt (a+b) F) :
    Γ ⊢[PRAAx] liftMul p F S H (coordinateVector F a) (coordinateVector F b) ≐
      coordinateVector F (a+b) := by
  let P := liftPacket p F S H
  let W := prescribedMonicWord p (succ H) F
  let q := pw p (succ H)
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H))
  have fit : Γ ⊢[PRAAx] lt W (pw q F) := lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two hq)
  have f := lift_fields (Γ := Γ) p F S H
  have e := monomial_product P W a b (le_congr (.eqRefl _) f.andE₁.eqSymm hq)
    (lt_congr (.eqRefl _) (congrAp2 powF f.andE₂.eqSymm f.andE₁.eqSymm) fit)
    (lt_congr (.eqRefl _) f.andE₂.eqSymm hab)
  have tensor : Γ ⊢[PRAAx] monicProductWord (modulus P) (width P) W ≐ monicProductWord q F W := by
    ipra_congr (monicProductWord (var 0) (var 1) (var 2) : PTm 3) with [f.andE₁,f.andE₂,.eqRefl W]
  ipra_rw [tensor] at e using [subst_productVector,subst_productTable]
  have cv (i : PTm n) : Γ ⊢[PRAAx] coordinateVector (width P) i ≐ coordinateVector F i := by
    ipra_congr (coordinateVector (var 0) (var 1) : PTm 2) with [f.andE₂,.eqRefl i]
  exact (product_congr _ _ _ (cv a).eqSymm (cv b).eqSymm).eqTrans (e.eqTrans (cv (a+b)))

theorem lift_unit_monomial (p F S H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] unit (liftPacket p F S H) ≐ coordinateVector F zero := by
  let P := liftPacket p F S H
  have f := (lift_fields (Γ := Γ) p F S H).andE₂
  have cv : Γ ⊢[PRAAx] coordinateVector (width P) zero ≐ coordinateVector F zero := by
    ipra_congr (coordinateVector (var 0) zero : PTm 1) with [f]
  refine .eqTrans ?_ cv
  refine packed_vectors_eq_of_entries (width P) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  dsimp only [P]
  ipra_enter [hl] with [hp,hF] using [Fermat.subst_prime,subst_liftPacket,subst_unit,
    subst_coordinateVector,width]
  ipra_scope l sh Δ shifting [p,F,S,H]
  let q := pw p' (succ H')
  let W := prescribedMonicWord p' (succ H') F'
  have hq := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ H'))
  have fit : Δ ⊢[PRAAx] lt W (pw q F') := lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two hq)
  exact (monic_raw_unit_digit_at q F' W S' l hq hF fit hl).eqTrans
    (coordinate_vector_at _ zero l hl).eqSymm

#print axioms monomial_decode
#print axioms lift_mul_monomial
#print axioms lift_unit_monomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
