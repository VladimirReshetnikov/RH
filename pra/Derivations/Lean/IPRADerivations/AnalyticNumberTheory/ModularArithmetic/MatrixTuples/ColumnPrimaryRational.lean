import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryTransform
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedSquares

/-! # Rational primary components

Use canonical integer codes for the entries. The norm identity
retains the common positive multiplier p^N − 1 on the left. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field belongs groupRank survivors reciprocal transportIndex)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open LeanProofs.IPRA.Combinatorics.FrameMoments (alternatingProduct)
open LeanProofs.IPRA.Analysis
open RationalSignedSquares (encode encode_at encode_nat squares_integer)
open RationalSignedPairing (squares)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalIntegerNormalization (integerCode integerCode_congr)
open RationalSignedInteger (code_mul normalize_one)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d H r e K a B : PTm n}

def primaryCode : PTm 2 := encode primary

theorem primaryCode_at (a x : PTm n) :
    inst2 primaryCode a x = integerCode (primary.val a x) :=
  encode_at _ _ _

theorem primaryCode_zero (hp : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] inst2 primaryCode zero (primaryData p N one (monus p one)) ≐
      integerCode (alternatingProduct p (pred N)) := by
  rw [primaryCode_at]
  exact integerCode_congr (primary_zero _ hp hn)

theorem primaryCode_zero_other (h : Γ ⊢[PRAAx] valid p d H) (hn : Γ ⊢[PRAAx] le one N)
    (v : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ monus p one)) :
    Γ ⊢[PRAAx] inst2 primaryCode zero (primaryData p N d H) ≐ natCode zero := by
  rw [primaryCode_at]
  exact encode_nat (primary_zero_other _ h hn v)

theorem primaryCode_class (h : Γ ⊢[PRAAx] valid p d H) (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] belongs p N one B) (ha : Γ ⊢[PRAAx] lt a (survivors p N one)) :
    Γ ⊢[PRAAx] inst2 primaryCode (transportIndex p N one (reciprocal p N one B) B a) (primaryData p N d H) ≐
      inst2 primaryCode a (primaryData p N d H) := by
  rw [primaryCode_at,primaryCode_at]
  exact integerCode_congr (primary_class_at _ h hf hb ha)

theorem primaryCode_disjoint (a : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (k : Γ ⊢[PRAAx] valid p e K) (hn : Γ ⊢[PRAAx] le one N)
    (v : Γ ⊢[PRAAx] neg (d ≐ e ⋏ H ≐ K)) :
    Γ ⊢[PRAAx] (inst2 primaryCode a (primaryData p N d H) ≐ natCode zero) ⋎
      (inst2 primaryCode a (primaryData p N e K) ≐ natCode zero) := by
  rw [primaryCode_at,primaryCode_at]
  ipra_cases (primary_disjoint zero zero a h k hn v) as [left,right]
  · exact .orI₁ (encode_nat left)
  exact .orI₂ (encode_nat right)

theorem primaryCode_squares (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) (hr : Γ ⊢[PRAAx] le one r)
    (e : Γ ⊢[PRAAx] N ≐ d*r) :
    Γ ⊢[PRAAx] multiply (natCode (monus (pw p N) one))
      (squares primaryCode (survivors p N one) (primaryData p N d H)) ≐ natCode (r * survivors p N one) :=
  (multiply_congr (normalize_one _) (squares_integer _ _ _)).eqTrans
    ((code_mul _ _).eqTrans (encode_nat (primary_squares h hn hr e)))

#print axioms primaryCode_class
#print axioms primaryCode_disjoint
#print axioms primaryCode_squares

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
