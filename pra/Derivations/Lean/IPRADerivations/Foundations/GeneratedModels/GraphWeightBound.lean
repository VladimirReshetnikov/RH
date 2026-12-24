import IPRADerivations.Foundations.GeneratedModels.GraphCover
import IPRADerivations.Foundations.RatioExponentBound

/-! # A graph cover from two finite weight estimates

Suppose the covering table has r distinct pairs. At one sufficiently
large cutoff L, compare a lower estimate L ≤ A (s/t)^M with an upper
estimate (a/b)^r ≤ B L where s/t ≤ a/b and a/b ≥ 1. The same argument
works for every extra point, with no common bound on the table lengths. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RatioExponentBound (lower_of_le exponent_le)

variable {D : PRAModel} {x : D.V} {V F G : PTm 2} {N M z w y r a b s t A B L : PTm 1}

theorem graphCovered.of_weights
    (rows : ∀ i, lt i M ∈ theory D x → hasPair D x F G N z (inst2 V i w) i)
    (point : hasPair D x F G N z y r)
    (ht : le one t ∈ theory D x) (hb : le one b ∈ theory D x)
    (grow : le b a ∈ theory D x) (ord : le (s*b) (a*t) ∈ theory D x)
    (cut : lt (A * pw (A*B) M) L ∈ theory D x)
    (lo : le (L * pw t M) (A * pw s M) ∈ theory D x)
    (hi : let k := size (joint F G) N z
          le (pw a k) (B * L * pw b k) ∈ theory D x) :
    graphCovered D x V M w y r := by
  refine ⟨F,G,N,z,?_,rows,point⟩
  dsimp only at hi
  ipra_derive [ht,hb,grow,ord,cut,lo,hi]
  exact exponent_le hb grow cut (lower_of_le ht ord lo) hi

#print axioms graphCovered.of_weights

end LeanProofs.IPRA.Foundations.BoundedClasses
