import IPRADerivations.Algebra.FiniteAlgebra.Pivot.PivotMatrix
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Core.BinderTactics

/-! # Negation of a packed quotient

Negation scales the live coordinates by the residue of minus one.
In particular the negative quotient of a zero target vanishes for
every pivot and multiplication table. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 3000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (negativeWord negative_word_at subst_negativeWord)
open HeckeColengthPivotQuotient (findQuotient quotient_zero)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zeroCoordinates scaledCoordinates)

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem remainder_multiple (q x : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (q*x) q ≐ zero := by
  have hq' := Common.pos_of_one_le hq
  exact (congrAp2 remF (zero_add (q*x)).eqSymm (.eqRefl q)).eqTrans
    ((rem_add_mul' hq').eqTrans (rem_zero q))

private theorem neg_scale_add (q x : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monus q one*x+x ≐ q*x :=
  (congrAdd (.eqRefl _) (one_mul x).eqSymm).eqTrans
    ((add_mul _ _ _).eqSymm.eqTrans
      (congrMul ((add_comm _ _).eqTrans (eq_add_of_le hq).eqSymm) (.eqRefl x)))

private theorem neg_residue_scale (q x : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hx : Γ ⊢[PRAAx] le x q) :
    Γ ⊢[PRAAx] rem (monus q x) q ≐ rem (monus q one*x) q :=
  rem_of_balanced_add (Common.pos_of_one_le hq)
    ((add_comm _ _).eqTrans (eq_add_of_le hx).eqSymm) (neg_scale_add q x hq)
    (.eqRefl _) ((congrAp2 remF ((mul_comm q one).eqTrans (one_mul q)).eqSymm (.eqRefl q)).eqTrans
      ((remainder_multiple q one hq).eqTrans (remainder_multiple q x hq).eqSymm))

/-- The literal negative quotient word is multiplication by minus one
in every coordinate of the original decoded quotient basis. -/
theorem negative_word_is_scaled (P W : PTm k) (hq : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] scaledCoordinates (modulus P) (width P) (monus (modulus P) one)
      (residueWordVector (modulus P) (width P) W) (negativeWord P W) := by
  unfold scaledCoordinates
  ipra_enter [live] with [hq] using [modulus, width, subst_fstT, subst_sndT,
    subst_negativeWord, residueWordVector, TerminalRowMultiplicity.subst_digitRows, PTm.subst_monus]
  have read := negative_word_at (Syn.shift P) (Syn.shift W) (var 0) live
  have word := residue_word_vector_at (modulus (Syn.shift P)) _ (Syn.shift W) (var 0) live
  refine read.eqTrans ((neg_residue_scale _ _ hq (le_of_lt (rem_lt _ _ hq))).eqTrans ?_)
  exact congrAp2 remF (congrMul (.eqRefl _) word.eqSymm) (.eqRefl _)

/-- The two opposite residues sum to zero in the same packet. -/
theorem add_negative_remainder (q x : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (x + rem (monus q one*x) q) q ≐ zero := by
  have positive := Common.pos_of_one_le hq
  exact (rem_add_congr positive (.eqRefl (rem x q)) (rem_rem' _ positive)).eqTrans
    ((congrAp2 remF ((add_comm _ _).eqTrans (neg_scale_add q x hq)) (.eqRefl q)).eqTrans
      (remainder_multiple q x hq))

/-- The actual negative quotient supplied to the pivot matrix has
zero coordinates, hence its product with any previous row vanishes. -/
theorem negative_quotient_zero (P C X Y : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hy : Γ ⊢[PRAAx] zeroCoordinates Y (width P)) :
    Γ ⊢[PRAAx] zeroCoordinates (negativeWord P (findQuotient P C X Y)) (width P) := by
  have scaled := negative_word_is_scaled P zero hq
  have gone := packed_zero_coordinates (Γ := Γ) (modulus P) (width P)
  have eq : Γ ⊢[PRAAx] negativeWord P zero ≐ negativeWord P (findQuotient P C X Y) := by
    ipra_congr (negativeWord (var 0) (var 1) : PTm 2)
      with [.eqRefl P, (quotient_zero P C X Y hq hy).eqSymm]
  refine TerminalJetResidueProducts.zero_coordinates_congr _ eq ?_
  unfold zeroCoordinates
  refine .allI (.impI ?_)
  have hi : (lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift (width P)) := Prf.hyp0
  have term := scaled.allOpen.wk.impE hi
  have z := gone.allOpen.wk.impE hi
  exact term.eqTrans ((congrAp2 remF (mul_eq_zero_of_right z) (.eqRefl _)).eqTrans (rem_zero _))

#print axioms negative_word_is_scaled
#print axioms add_negative_remainder
#print axioms negative_quotient_zero

end LeanProofs.IPRA.Algebra.FiniteAlgebra
