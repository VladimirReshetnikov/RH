import IPRADerivations.Algebra.FiniteSeries.JetMapWords

/-! # A coefficient homomorphism maps a sum of words term by term

`jet_map_words` computes the image of the word table of a packed sum, given
for each summand a body that describes its image. Usually the image of a
summand is the word table of the same body evaluated at other data: the same
construction in the target packet.

* `jet_map_word_sum`: if a coefficient homomorphism maps the word table of
  each summand `g i y` to the word table of `g i z` in the target packet, then
  it maps the word table of the sum over `y` to the word table of the sum
  over `z`.

So a construction that is a sum of words is natural in the coefficient packet
as soon as its summands are. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The image of the word table of a sum is the word table of the sum with the same body, when
this holds for every summand. -/
theorem jet_map_word_sum (f g : PTm 2) (Q D R S p I r s x d L m y z : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetMap f (wordLength (Syn.shift d) (Syn.shift L)) (Syn.shift x)
        (wordTable (Syn.shift d) (Syn.shift L) (Syn.shift Q) (Syn.shift D)
          (inst2 g (var 0) (Syn.shift y))) ≐
      wordTable (Syn.shift d) (Syn.shift L) (Syn.shift p) (Syn.shift I)
        (inst2 g (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] jetMap f (wordLength d L) x
        (wordTable d L Q D (jetSum g Q D (wordBlock d L) m y)) ≐
      wordTable d L p I (jetSum g p I (wordBlock d L) m z) := by
  refine (jet_map_words f g (wordLift g) Q D R S p I r s x d L m y
    (wordLiftData d L p I z) h ?_).eqTrans (word_table_sum g d L p I m z).eqSymm
  ipra_enter [hi] using [subst_wordLiftData]
  exact (rows.allOpen.wk.impE hi).eqTrans (word_lift_at g _ _ _ _ _ _).eqSymm

#print axioms jet_map_word_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
