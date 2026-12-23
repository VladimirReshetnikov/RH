import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RatioProducts
import IPRADerivations.Foundations.WeightedFibers

/-! # Grouping the exponents of a prime-power product

The grouping map does not have to be injective or surjective.
Every factor contributes to the denominator, even those whose
numerator receives no weight. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalRatioPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.NaturalHistogram (fiber routed total_fibers)
open RationalFiniteProduct (product)
open RationalPrimeValuation (ratio subst_ratio)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem grouped_product (F f g : PTm 2) (p N J z x y K u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N)))
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 F (var 0) (Syn.shift z) ≐ ratio (Syn.shift p)
        (Syn.shift K * fiber f g (Syn.shift J) (Syn.shift x) (Syn.shift y) (var 0)) (Syn.shift u))) :
    Γ ⊢[PRAAx] product F N z ≐ ratio p (K*ap2 (sumF f) J x) (N*u) := by
  let a := oB (routed f g)
  let t := pairT J (pairT x y)
  refine (ratio_product_uniform F (LeanProofs.IPRA.PairedSum.scaleB a) p N z (pairT K t) u hp ?_).eqTrans ?_
  · unfold t
    ipra_enter [hi]
    ipra_scope i sh Δ shifting [K,J,x,y]
    ipra_rw [LeanProofs.IPRA.PairedSum.scale_at a i K' (pairT J' (pairT x' y'))] using [subst_ratio]
    exact row.allOpen.wk.impE hi
  · unfold t a
    ipra_rw [LeanProofs.IPRA.PairedSum.sum_scale,total_fibers f g N J x y fit] using [subst_ratio]

#print axioms grouped_product

end LeanProofs.IPRA.Analysis.RationalRatioPowers
