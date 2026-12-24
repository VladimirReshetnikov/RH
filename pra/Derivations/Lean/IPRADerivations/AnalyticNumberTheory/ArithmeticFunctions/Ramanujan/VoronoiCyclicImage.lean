import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiAnnihilatorScale
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiCommutator
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrimeTest
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CocycleFibres
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedCyclicImage

/-! # A single cyclic generator suffices for the positive twist bound

The zero image needs no prime. In the cyclic case the hypotheses
give one split prime with the Jacobi tests, and express the scaled
commutator as a multiple of the scaled value at that prime. No
inversion of the scale or loss of precision is required. Existence
of the prime and vanishing on principal divisors remain inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (zero_image cyclic_image)
open ModularArithmetic.ScalarCocycle (step conjugates compatible)
open NewtonUnitMatrix (term)
open VoronoiFactors (multiplier)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e p q h m : PTm n} {u v z s b : ZT n}

theorem term_of_zero_image (N p e : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (zero : Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (imageScale N p e) * z)))
    (prod : Γ ⊢[PRAAx] step m one z u v) (odd : Γ ⊢[PRAAx] dvd m (zabs (v+u))) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (term N e) * u)) :=
  commutator (zero_image hm (image_scale_dvd N p e) zero)
    (ModularArithmetic.ScalarCocycle.difference prod) odd

theorem term_of_generator (x r t : ZB) (w k : PTm n)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*(N*pw p k))
    (conj : Γ ⊢[PRAAx] conjugates x r t N (pw p k) e w)
    (atOne : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val one w - ZT.ofNat (imageScale N p e) * s)))
    (atNeg : Γ ⊢[PRAAx] dvd (pw p k) (zabs (x.val (monus (N*pw p k) one) w + x.val one w)))
    (tests : Γ ⊢[PRAAx] primeZeros x q h (N*pw p k) (pw p k) (multiplier N p) w)
    (gen : Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (imageScale N p e) * z -
      b * (ZT.ofNat (imageScale N p e) * s))))
    (prod : Γ ⊢[PRAAx] step (pw p k) one z u v)
    (odd : Γ ⊢[PRAAx] dvd (pw p k) (zabs (v+u))) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs (ZT.ofNat (term N e) * u)) := by
  have hm := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have kill := prime_annihilation x w k large he hp hq hh level
    (compatible x r t e w hm conj) atOne atNeg tests
  exact commutator (cyclic_image hm (image_scale_dvd N p e) gen kill)
    (ModularArithmetic.ScalarCocycle.difference prod) odd

#print axioms term_of_zero_image
#print axioms term_of_generator

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
