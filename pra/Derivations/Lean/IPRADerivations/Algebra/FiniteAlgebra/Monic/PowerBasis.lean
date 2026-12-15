import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicResidueReadback
import IPRADerivations.Algebra.FiniteAlgebra.Monic.ResidueScalar
import IPRADerivations.Algebra.PolynomialWords.BinomialReduction

/-! Power-basis vectors, their products and constant words in a monic quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord monicPowerWord subst_monicPowerWord)
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthMonicResidueReadback (monic_basis_product_vector)
open HeckeColengthMonicWordMultiplication (reduced_word_product_basis)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basis (q D i : PTm n) := residueWordVector q D (pw q i)
ipra_subst basis [residueWordVector, subst_digitRows]

theorem packet_product (P R i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hR : Γ ⊢[PRAAx] lt R (pw (modulus P) (width P)))
    (hi : Γ ⊢[PRAAx] lt i (width P)) (hj : Γ ⊢[PRAAx] lt j (width P)) :
    let q := modulus P
    let D := width P
    let T := productTable P (monicProductWord q D R)
    Γ ⊢[PRAAx] productVector q T D (basis q D i) (basis q D j) ≐
      residueWordVector q D (monicPowerWord q D R i j) := by
  intro q D T
  refine (monic_basis_product_vector P (D+D) R i j hq hD hR (le_refl _) hi hj).eqTrans ?_
  ipra_rw [reduced_word_product_basis q (D+D) D R i j hq hR (le_refl _) hi hj]
    using [residueWordVector, subst_digitRows]

theorem basis_product_of_dimensions (q D R P i j : PTm n)
    (eq : Γ ⊢[PRAAx] modulus P ≐ q) (ed : Γ ⊢[PRAAx] width P ≐ D)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt i D) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] productVector (modulus P) (productTable P (monicProductWord q D R)) (width P)
      (basis q D i) (basis q D j) ≐
      residueWordVector q D (monicPowerWord q D R i j) := by
  have e := packet_product P R i j (le_congr (.eqRefl _) eq.eqSymm hq)
    (le_congr (.eqRefl _) ed.eqSymm hD)
    (lt_congr (.eqRefl _) (congrAp2 powF ed eq).eqSymm hR)
    (lt_congr (.eqRefl _) ed.eqSymm hi) (lt_congr (.eqRefl _) ed.eqSymm hj)
  dsimp only at e
  ipra_rw [eq,ed] at e using [subst_productVector,subst_productTable,subst_basis,
    subst_monicProductWord,residueWordVector,subst_digitRows,subst_monicPowerWord]
  ipra_rw [eq,ed] using [subst_productVector]
  exact e

private theorem constant_at (q D c l : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hl : Γ ⊢[PRAAx] lt l D) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] entry (residueWordVector q D c) l ≐
      entry (scalarVector q D c (basis q D zero)) l := by
  have pos := le_trans Common.one_le_two hq
  have hD := le_trans (Common.one_le_succ l) hl
  have reduced := (psmul_low_word (r := c) pos hq hD).eqTrans
    ((congrAp2 remF (Common.mul_one_right _) (.eqRefl _)).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le pos) hc).andE₂)
  have digit := (residue_word_vector_at q D (pw q zero) l hl).eqTrans
    (coef_congr (.eqRefl q) (pw_zero q) (.eqRefl l))
  refine (residue_word_vector_at q D c l hl).eqTrans ?_
  exact (coef_congr (.eqRefl q) reduced.eqSymm (.eqRefl l)).eqTrans
    ((psmul_coef _ _ _ _ pos hl).eqTrans
      ((congrAp2 remF (congrMul (.eqRefl _) digit.eqSymm) (.eqRefl _)).eqTrans
        (scalar_vector_at _ _ _ _ _ hl).eqSymm))

theorem constant_word (q D c : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] residueWordVector q D c ≐ scalarVector q D c (basis q D zero) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,hc] using [residueWordVector,subst_digitRows,subst_entry,
    subst_scalarVector,subst_basis]
  exact constant_at _ _ _ _ hq hl hc

#print axioms packet_product
#print axioms basis_product_of_dimensions
#print axioms constant_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.MonicBasis
  (basis subst_basis packet_product basis_product_of_dimensions constant_word)

end LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
