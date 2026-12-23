import IPRADerivations.Algebra.FiniteAlgebra.Monic.UnitDigits
import IPRADerivations.Algebra.FiniteAlgebra.Monic.PowerBasis

/-! # The unit in any packet for a monic polynomial

The certificate identifies the unit with the constant basis vector.
Idempotence uses the product of basis indices zero and zero, so a
representation with a known unit can skip the certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord monicPowerWord)
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthPackedMinor (modulus width unitWord residuePacket)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueAlgebra (productVector packed_vectors_eq_of_entries product_congr)
open HeckeColengthResidueUnitSearch (unitBit subst_unitBit)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem seed_fields (q d U : PTm n) :
    let P := residuePacket q d zero zero U
    Γ ⊢[PRAAx] (modulus P ≐ q) ⋏ (width P ≐ d) ⋏ (unitWord P ≐ U) := by
  have dims := fst_pair (Γ := Γ) (pairT q d) (pairT zero (pairT zero U))
  have tail := snd_pair (Γ := Γ) (pairT q d) (pairT zero (pairT zero U))
  have word := (congrSnd ((congrSnd tail).eqTrans (snd_pair zero (pairT zero U)))).eqTrans
    (snd_pair zero U)
  exact .andI ((congrFst dims).eqTrans (fst_pair q d))
    (.andI ((congrSnd dims).eqTrans (snd_pair q d)) word)

theorem certified_unit_basis (q d R P : PTm n)
    (eq : Γ ⊢[PRAAx] modulus P ≐ q) (ed : Γ ⊢[PRAAx] width P ≐ d)
    (cert : Γ ⊢[PRAAx] unitBit P (monicProductWord q d R) (unitWord P) ≐ one)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] lt R (pw q d)) :
    Γ ⊢[PRAAx] unitVector P ≐ basis q d zero := by
  have e : Γ ⊢[PRAAx] unitVector P ≐ basis q (width P) zero := by
    refine packed_vectors_eq_of_entries (width P) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
    ipra_enter [hl] with [eq,ed,cert,hq,hd,hR] using [subst_entry,subst_basis,
      unitVector,residueWordVector,subst_digitRows,width,modulus,unitWord,subst_unitBit,
      subst_monicProductWord]
    ipra_scope l sh Δ shifting [q,d,R,P]
    exact (certified_unit_digit_at q' d' R' P' l eq ed cert hq hd hR hl).eqTrans
      ((residue_word_vector_at q' _ (pw q' zero) l hl).eqTrans (power_digit q' zero l hq)).eqSymm
  refine e.eqTrans ?_
  ipra_rw [ed] using [subst_basis]

theorem unit_square_of_basis (q d R P U : PTm n)
    (eq : Γ ⊢[PRAAx] modulus P ≐ q) (ed : Γ ⊢[PRAAx] width P ≐ d)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] lt R (pw q d))
    (unit : Γ ⊢[PRAAx] U ≐ basis q d zero) :
    Γ ⊢[PRAAx] productVector (modulus P) (productTable P (monicProductWord q d R))
      (width P) U U ≐ U := by
  refine (product_congr _ _ _ unit unit).eqTrans ?_
  refine (basis_product_of_dimensions q d R P zero zero eq ed hq hd hR hd hd).eqTrans ?_
  refine Prf.eqTrans ?_ unit.eqSymm
  have low := (remAt_congr (.eqRefl q) (.eqRefl d) (.eqRefl d) (.eqRefl R)
    (congrAp2 powF (zero_add zero) (.eqRefl q)) (.eqRefl d)).eqTrans
    (rem_of_low q d d R _ hq hR (pw_lt_exp hq (show Γ ⊢[PRAAx] lt zero d from hd)))
  unfold monicPowerWord
  ipra_rw [low] using [residueWordVector,subst_digitRows]

#print axioms seed_fields
#print axioms certified_unit_basis
#print axioms unit_square_of_basis

end LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
