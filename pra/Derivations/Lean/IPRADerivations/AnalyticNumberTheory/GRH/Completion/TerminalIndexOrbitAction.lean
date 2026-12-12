import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitSolve

/-! The same cyclic basis handles every field multiplier. The right-hand
side for the minors is a rational matrix product. A rational gain factor
can be absorbed into the product before testing the first column. -/

set_option autoImplicit false
set_option maxHeartbeats 255000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalMatrixProductDeterminant (product)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalIndexSplit (commute commute_scale dilate scaleMatrix dilate_lift)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (same mul lift compose symm trans refl assoc lift_product)
open TerminalInverseColumn (represented)
open TerminalLatticeMap (carries)
open TerminalLocalCoefficient (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def image (F Y B m : PTm n) := product (multiplicationMatrix F Y m) B m

ipra_subst image

theorem product_action (F Y B m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hy : Γ ⊢[PRAAx] rowShape Y m zero) :
    Γ ⊢[PRAAx] same (mul (action F Y m) (lift B m) m) (lift (image F Y B m) m) m := by
  have a : Γ ⊢[PRAAx] same (lift (multiplicationMatrix F Y m) m) (action F Y m) m :=
    represented _ _ _ hm hf hy
  have b := compose (symm a) (refl (lift B m) m)
  have d := symm (lift_product (Γ := Γ) (multiplicationMatrix F Y m) B m)
  exact trans b d

theorem ordinary (p F K Y C B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (hc : Γ ⊢[PRAAx] coefficients p C m)
    (h : Γ ⊢[PRAAx] shifts (action F K m) C B m)
    (t : Γ ⊢[PRAAx] minors p B (image F Y B m) m) :
    Γ ⊢[PRAAx] carries p (action F Y m) B B (coordinatesAt C B (image F Y B m) m) m :=
  map_of_minors _ _ _ _ _ _ _ hp hn hc h (commute F K Y m) (product_action _ _ _ _ hm hf hy) t

theorem scaled (p F K Y C B m c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (hc : Γ ⊢[PRAAx] coefficients p C m)
    (h : Γ ⊢[PRAAx] shifts (action F K m) C B m)
    (t : Γ ⊢[PRAAx] minors p B (dilate c (image F Y B m) m) m) :
    Γ ⊢[PRAAx] carries p (mul (scaleMatrix c m) (action F Y m) m) B B
      (coordinatesAt C B (dilate c (image F Y B m) m) m) m := by
  have a := commute_scale (Γ := Γ) (action F K m) c (action F Y m) m
  have b := compose (refl (scaleMatrix c m) m) (commute (Γ := Γ) F K Y m)
  have d := symm (assoc (Γ := Γ) (scaleMatrix c m) (action F Y m) (action F K m) m)
  have e := trans (trans a b) d
  have u := compose (refl (scaleMatrix c m) m) (product_action F Y B m hm hf hy)
  have w := assoc (Γ := Γ) (scaleMatrix c m) (action F Y m) (lift B m) m
  have l := symm (dilate_lift (Γ := Γ) c (image F Y B m) m)
  have v := trans (trans w u) l
  exact map_of_minors _ _ _ _ _ _ _ hp hn hc h e v t

#print axioms ordinary
#print axioms scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit
