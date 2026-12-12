import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitImageDecode

/-! Specialize the code to the argument of the actual tally.
The projections determine the normalized group word, and the
group rank recovers its original index. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB allB wit ex_intro sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec sel_rank rank_lt_size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace LocalImages

def source (p N s V d u : PTm n) := pairT d (pairT V (data p N s u))

ipra_subst source

theorem source_header (p N s V d u : PTm n) :
    Γ ⊢[PRAAx] header (source p N s V d u) ≐ parameters p N s := by
  unfold source header data
  ipra_pair_simp

theorem source_size (p N s V d u : PTm n) :
    Γ ⊢[PRAAx] groupSize (source p N s V d u) ≐ survivors p N s := by
  dsimp only [groupSize]
  ipra_rw [source_header] using [subst_survivors]
  unfold parameters
  ipra_pair_simp using [subst_survivors]

theorem source_width (p N s V d u : PTm n) :
    Γ ⊢[PRAAx] width (source p N s V d u) ≐ base p N := by
  unfold width
  ipra_rw [source_header] using [subst_base]
  unfold parameters
  ipra_pair_simp using [subst_base]

theorem source_word (p N s V d u g : PTm n) :
    Γ ⊢[PRAAx] groupAt (source p N s V d u) g ≐ groupWord p N s g := by
  dsimp only [groupAt]
  ipra_rw [source_header] using [subst_groupWord]
  unfold parameters
  ipra_pair_simp using [subst_groupWord]

theorem width_pos (p N s V d u : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (width (source p N s V d u)) :=
  le_congr (.eqRefl _) (source_width _ _ _ _ _ _).eqSymm
    (pw_one_le (le_trans Common.one_le_two hp) (N*N))

theorem word_range (K : PTm 2) (p N s V d u g : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] live K (source p N s V d u) g) :
    let z := source p N s V d u
    Γ ⊢[PRAAx] lt (groupAt z g) (pw (width z) s) := by
  intro z
  have hg := lt_congr (.eqRefl _) (source_size _ _ _ _ _ _) h.andE₁
  unfold z
  ipra_rw [source_word,source_width] using [subst_groupWord,subst_base]
  exact (word_belongs _ _ _ _ f hg).andE₁

theorem injective (K : PTm 2) (p N s V d u g h : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (a : Γ ⊢[PRAAx] live K (source p N s V d u) g)
    (b : Γ ⊢[PRAAx] live K (source p N s V d u) h)
    (e : Γ ⊢[PRAAx] code K s (source p N s V d u) g ≐ code K s (source p N s V d u) h) :
    Γ ⊢[PRAAx] g ≐ h := by
  have words := same_word _ _ _ _ _ (width_pos _ _ _ _ _ _ f.andE₁) a b
    (word_range _ _ _ _ _ _ _ _ f a) (word_range _ _ _ _ _ _ _ _ f b) e
  ipra_rw [source_word,source_word] at words using [subst_groupWord]
  have hg := lt_congr (.eqRefl _) (source_size _ _ _ _ _ _) a.andE₁
  have hh := lt_congr (.eqRefl _) (source_size _ _ _ _ _ _) b.andE₁
  have eq := rank_word _ _ _ _ f hg
  ipra_rw [words] at eq using [subst_groupRank]
  exact eq.eqSymm.eqTrans (rank_word _ _ _ _ f hh)

#print axioms source_size
#print axioms source_word
#print axioms injective

end LocalImages

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
