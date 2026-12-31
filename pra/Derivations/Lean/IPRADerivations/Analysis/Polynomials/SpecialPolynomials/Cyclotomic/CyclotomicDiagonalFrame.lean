import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBinomialGram
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicGramFrame
import IPRADerivations.DiophantineNumberTheory.BiquadraticFamilyNorm

/-! # Integral diagonal frames for pairs of signatures

For an order P = 6d with d below the degree, embed the sixth
root as Z^d. At each prime component of K the resulting polynomial
diagonal has signed Gram matrix with clearing factor one. The two
signatures may have different ranks and use different masks. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.BiquadraticNegativeNorm
  (constants linears family_norm)
open LeanProofs.IPRA.QBody (signature pairDiagonal)
open ModularArithmetic.PrimePowerCRT (primePart part_positive)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagonalArgs (T d K x : PTm n) := pairT T (pairT d (pairT K x))

private def dataField : PTm 2 := sndT (sndT (sndT (var 1)))
def diagonalParameter : PTm 2 := fstT dataField
private def offset : PTm 2 := fstT (sndT dataField)
private def precision : PTm 2 := Valuation.val (var 0) (fstT (sndT (sndT dataField)))

def diagonalFrame (f size : PTm 2) :=
  pairDiagonal (constants f diagonalParameter precision) (linears f diagonalParameter precision) size offset

theorem diagonal_parameter (T P U V d K x p : PTm n) :
    Γ ⊢[PRAAx] inst2 diagonalParameter p (frameArgs P U V (diagonalArgs T d K x)) ≐ T := by
  ipra_eval [diagonalParameter,dataField,frameArgs,diagonalArgs]

private theorem offset_at (T P U V d K x : PTm n) :
    Γ ⊢[PRAAx] inst2 offset zero (frameArgs P U V (diagonalArgs T d K x)) ≐ d := by
  ipra_eval [offset,dataField,frameArgs,diagonalArgs]

private theorem precision_at (T P U V d K x p : PTm n) :
    Γ ⊢[PRAAx] inst2 precision p (frameArgs P U V (diagonalArgs T d K x)) ≐ Valuation.val p K := by
  ipra_eval! [precision,dataField,Valuation.subst_val,frameArgs,diagonalArgs]

theorem diagonal_gram (f g : PTm 2) (T P U V d K x p : PTm n)
    (h2 : Γ ⊢[PRAAx] dvd two T) (h3 : Γ ⊢[PRAAx] dvd (two+one) T)
    (hP : Γ ⊢[PRAAx] le one P) (h6 : Γ ⊢[PRAAx] P ≐ num 6*d)
    (hd : Γ ⊢[PRAAx] lt d (phi P)) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] gramTests (signature f) (signature g) (diagonalFrame f targetField)
      (diagonalFrame g sourceField) T P U V one one (diagonalArgs T d K x) (primePart p K) p := by
  let y := diagonalArgs T d K x
  let z := frameArgs P U V y
  have ho := order_field (Γ := Γ) P U V y
  have he := offset_at (Γ := Γ) T P U V d K x
  have hn (w : PTm 2) (N : PTm n) :=
    family_norm w diagonalParameter precision T K N p z (diagonal_parameter _ _ _ _ _ _ _ _)
      (precision_at _ _ _ _ _ _ _ _) hp h2 h3
  exact .andI
    (pair_product _ _ _ orderField targetField offset T _ P U V d p z ho (target_field _ _ _ _)
      he hP h6 hd (part_positive p K hp) (hn f U))
    (pair_product _ _ _ orderField sourceField offset T _ P V U d p z ho (source_field _ _ _ _)
      he hP h6 hd (part_positive p K hp) (hn g V))

#print axioms diagonal_parameter
#print axioms diagonal_gram

end LeanProofs.IPRA.Analysis.CyclotomicFrame
