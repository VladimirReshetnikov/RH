import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! Check premise order, name binding, and the empty context when applying
a derivation at a model point or in a maximal consistent theory. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Checks.DerivationTacticTests

open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.MaximalContexts (Consistent)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open_ipra

example {M : PRAModel} {x : M.V} (a : PTm 1) : le a a ∈ theory M x := by
  ipra_derive []
  exact le_refl _

example {M : PRAModel} {x : M.V} (a b c : PTm 1) (ha : le a b ∈ theory M x)
    (hb : le a b ∈ theory M x → le b c ∈ theory M x) : le a c ∈ theory M x := by
  -- Both inputs must be read before the first proof shadows ha.
  fail_if_success ipra_derive [ha, ha := hb ha]
  ipra_derive [ha, bc := hb ha]
  exact le_trans ha bc

example {n : ℕ} {T : Set (Fm PTm n)} (hmax : Maximal Consistent T) (a b c : PTm n)
    (ha : le a b ∈ T) (hb : le b c ∈ T) : le a c ∈ T := by
  fail_if_success ipra_derive [ha, hb]
  ipra_derive [hb, ha] using hmax
  exact le_trans ha hb

example {n : ℕ} {T : Set (Fm PTm n)} (hmax : Maximal Consistent T) (a : PTm n) :
    le a a ∈ T := by
  ipra_derive [] using hmax
  exact le_refl _

end LeanProofs.IPRA.Checks.DerivationTacticTests
