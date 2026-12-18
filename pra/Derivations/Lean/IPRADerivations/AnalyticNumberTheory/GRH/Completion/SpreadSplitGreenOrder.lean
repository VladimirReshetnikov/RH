import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenPrimitive

/-! # The exact degree and mass for the marked single-place labels

The computed group order supplies the exact quotient in the
degree table. Its remaining factors range from 1 through N−1. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames (reduced order_last)
open SpreadDualVolume (dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p r k M N : PTm n}

theorem Green.primitive_degree_exact (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] Green.primitiveDegree p N ≐ reduced p (pred N) := by
  have h := WordField.first_valid hp hn
  have positive := Common.one_le_mul _ _ (Green.square p N (WordField.pos h)).andE₁ (WordField.size_pos h)
  exact Green.rounded_exact _ _ _ positive (order_last hp hn)

theorem Bessel.marked_mass_exact (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le two (dimension r k)) (hm : Γ ⊢[PRAAx] le one M) :
    let N := dimension r k
    let t := reduced p (pred N)
    Γ ⊢[PRAAx] Bessel.goodMass p r k one M ≐ quo (Totient.phi (WordField.size p N)) N * (t*t) :=
  Bessel.marked_mass_of_order hp hd hm (order_last hp (le_trans Common.one_le_two hd))

#print axioms Green.primitive_degree_exact
#print axioms Bessel.marked_mass_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
