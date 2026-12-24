import IPRADerivations.Algebra.FiniteAlgebra.TranslationImage
import IPRADerivations.Algebra.FiniteAlgebra.TranslationShiftRecovery

/-! # An index inequality from shifts separated modulo an image -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.QuotientCoordinates (bounds eq_of_quo_rem_eq)

variable {M : PRAModel} {x : M.V} {p : TranslationTable} {F G H J : PTm 2}
variable {a b i j k r s u v w B c n : PTm 1}

theorem Shifts.packing (s : Shifts M x p F G H J B n) (l : Group M x p)
    (f : Hom M x p F) (a : Subgroup M x p H B) (g : Hom M x p G) :
    let h := p.cosetCount G H B
    Packing M x p F G (p.shifted (p.cosetRows G H B) J h) (n * h) := by
  intro h
  have split {k : PTm 1} (hk : lt k (n * h) ∈ theory M x) :=
    mem_and_iff.mp (ipra_fact [hk] => bounds n h k hk)
  constructor
  · intro k hk
    obtain ⟨t,i⟩ := split hk
    rw [shifted_at]
    exact l.closed (coset_row i).1 (s.into t)
  · intro k hk
    obtain ⟨t,i⟩ := split hk
    obtain ⟨b,e⟩ := coset_row i
    rw [shifted_at]
    ipra_derive [step := g.map b (s.into t),e,z := s.fixed t,u := l.left l.identity]
    exact step.eqTrans ((congrInst3 p.op e z (.eqRefl (var 0))).eqTrans u)
  · intro k w i j hk hw hi hj eq
    obtain ⟨r,b⟩ := split hk
    obtain ⟨v,c⟩ := split hw
    rw [shifted_at,shifted_at] at eq
    obtain ⟨low,high⟩ := s.recover l f a b c r v hi hj eq
    ipra_derive [low,high,b]
    exact eq_of_quo_rem_eq k w h (le_trans (Common.one_le_succ _) b) high low

/-- Each coset in the first kernel supplies n rows modulo the image
of F. The canonical rows of the second kernel give a matching cover. -/
theorem Shifts.index_bound (s : Shifts M x p F G H J B n) (l : Group M x p)
    (f : Hom M x p F) (a : Subgroup M x p H B) (g : Hom M x p G)
    (zero : ∀ {i}, lt i p.size ∈ theory M x → (read G (read F i) ≐ p.e) ∈ theory M x) :
    le (n * p.cosetCount G H B) (p.cosetCount F G p.size) ∈ theory M x :=
  (s.packing l f a g).le_cover (g.covering l F) l.toLaws f g zero

#print axioms Shifts.packing
#print axioms Shifts.index_bound

end LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable
