import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.RationalSquareRootBounds
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPositiveCover

/-! # Compute a rational upper radius for an arbitrary squared bound

Clamp the argument below at one and use the upper endpoint of
the integer square-root bracket. Its denominator is the original
denominator times the requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalSquareCover

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianRationalMetric (bounded subst_bounded)
open RationalArgmin (rationalLE transitive total)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed exact_bound)
open RationalPositiveCover (top bottom covers positive)
open RationalSquareRootBounds (root upper denominator root_unit_lower upper_square_strict
  upper_represents denominator_positive square)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H : PTm n}

def clamp (q : PTm n) := bottom q + monus (top q) (bottom q)
def value (q H : PTm n) := upper (clamp q) (bottom q) H
def numAt (q H : PTm n) := succ (root (clamp q) (bottom q) H)
def denAt (q H : PTm n) := denominator (bottom q) H

ipra_subst clamp
ipra_subst value
ipra_subst numAt
ipra_subst denAt

theorem cap (q : PTm n) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] rationalLE q (multiply (value q H) (value q H)) := by
  let A := clamp q
  let B := bottom q
  have hb := (positive (Γ := Γ) q).andE₂
  have e := fraction_order (top q) B A B hb hb (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right B (Common.le_add_monus _ _)))
  refine transitive (transitive (covers q) e) ?_
  have gt := upper_square_strict A B H hb hh
  ipra_cases total (fraction A B) (square (upper A B H)) as [ok,bad] with [gt]
  · exact ok
  · exact (gt.impE bad).botE _

theorem radius (q : PTm n) (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le one (denAt q H) ⋏ le (denAt q H) (numAt q H) ⋏
      bounded (embed (value q H)) (numAt q H) (denAt q H) := by
  have hb := (positive (Γ := Γ) q).andE₂
  have d := denominator_positive _ _ hb hh
  have h := root_unit_lower (Γ := Γ) (clamp q) (bottom q) H (le_add_right _ _)
  refine .andI d (.andI (le_trans h (le_of_lt (le_refl _))) ?_)
  have b := exact_bound d (upper_represents (clamp q) _ _ hb hh)
  ipra_rw [zabs_ofNat] at b using [subst_bounded]
  exact b

#print axioms cap
#print axioms radius

end LeanProofs.IPRA.Analysis.RationalSquareCover
