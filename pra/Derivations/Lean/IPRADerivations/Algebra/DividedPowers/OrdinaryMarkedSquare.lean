import IPRADerivations.Algebra.DividedPowers.OrdinaryRescale
import IPRADerivations.Algebra.DividedPowers.OrdinaryConstants

/-! # Moving Gaussian corrections and rescaling a marked identity

The two correction factors only have to agree after multiplication
by the given quotient. Neither correction has to be inverted. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem correct_marked_square (r F f H h G : PTm n) (M : Jet c)
    (raw : let j := ofJet c
      j (jetRescale c.q c.F c.R c.S c.N r F) ^ 2 = (j f * j G)^2 * M)
    (corr : let j := ofJet c
      j h = j G * j (jetRescale c.q c.F c.R c.S c.N r H)) :
    let j := ofJet c
    let mul := jetMul c.q c.F c.R c.S c.N
    j (jetRescale c.q c.F c.R c.S c.N r (mul F H)) ^ 2 = j (mul f h)^2 * M := by
  dsimp only at raw corr ⊢
  rw [of_jet_rescale_mul, _root_.mul_pow, raw, of_jet_mul, corr]
  ring

theorem rescale_marked_square (r X F f t x : PTm n)
    (h : let j := ofJet c
      j (jetRescale c.q c.F c.R c.S c.N r F)^2 = j f^2 * (1 + constant c t * j x)) :
    let j := ofJet c
    let D := jetRescale c.q c.F c.R c.S c.N
    j (D r (D X F)) ^ 2 = j (D X f)^2 * (1 + constant c t * j (D X x)) := by
  have ct : jetRescaleHom c X (constant c t) = constant c t :=
    (of_jet_congr c (jet_rescale_const _ _ _ _ _ _ _)).trans (of_jet_reduced c _)
  have eq := congrArg (jetRescaleHom c X) h
  rw [map_pow,map_mul,map_pow,map_add,map_one,map_mul,ct,rescale_jet,rescale_jet,rescale_jet] at eq
  dsimp only
  rw [of_jet_rescale_comm]
  exact eq

#print axioms correct_marked_square
#print axioms rescale_marked_square

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
