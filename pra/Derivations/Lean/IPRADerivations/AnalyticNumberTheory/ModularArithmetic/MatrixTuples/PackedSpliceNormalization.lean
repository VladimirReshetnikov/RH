import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionSingleton
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSpliceSupport

/-! # Normalization of supported splices to companion form -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p M N d t A B C z K L : PTm n}

variable {S D : PTm 2}

def normalized (p N B : PTm n) :=
  let K := cyclicRows p N B
  conjugate p N K (frameInverse p N N K) B

ipra_subst normalized [subst_cyclicRows,subst_frameInverse,subst_conjugate]

theorem normalized_supported (hp : Γ ⊢[PRAAx] le two p)
    (v : Γ ⊢[PRAAx] hessenberg p N B) (h : Γ ⊢[PRAAx] homSupport p M N d B C ≐ one) :
    Γ ⊢[PRAAx] supportedCompanion p M N d (normalized p N B) C := by
  have u := le_trans Common.one_le_two hp
  have a := (frameInverse_spec (cyclicRows_frame hp v)).andE₂
  have b := reverse_inverse hp (cyclicRows_lt _ _ u) a
  have e : Γ ⊢[PRAAx] sameHead p N B B := by
    unfold sameHead
    ipra_enter [_hi] using [subst_row]
    exact .eqRefl _
  exact .andI (conjugate_lt _ _ _ _ u) (.andI (hessenberg_to_companion hp e v b)
    ((conjugate_support _ _ _ _ hp a b).eqTrans h))

theorem splice_recover (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hd : Γ ⊢[PRAAx] le one d)
    (ht : Γ ⊢[PRAAx] le one t) (hm : Γ ⊢[PRAAx] le N M)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) (chart : Γ ⊢[PRAAx] rowChart S p d C z)
    (units : Γ ⊢[PRAAx] rightUnits S D p d z) (b : Γ ⊢[PRAAx] companion p t B)
    (s : Γ ⊢[PRAAx] onlyCompanion p M t d B C)
    (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (h : Γ ⊢[PRAAx] sameHead p N A (splice p N d t C B))
    (w : Γ ⊢[PRAAx] homSupport p M N d A C ≐ one) :
    Γ ⊢[PRAAx] A ≐ splice p N d t C B := by
  have u := le_trans Common.one_le_two hp
  have e := supported_splice hp hn hd ht hm hc chart units b ha h w
  have f := onlyCompanion_at s (.andI (finalBlock_lt _ _ _ _ u)
    (.andI (splice_final_companion u hn ha h b) (final_support hp hn e w)))
  refine e.eqTrans ?_
  ipra_rw [f] using [subst_splice]

theorem normalized_splice_unique (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hd : Γ ⊢[PRAAx] le one d)
    (ht : Γ ⊢[PRAAx] le one t) (hm : Γ ⊢[PRAAx] le N M)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) (chart : Γ ⊢[PRAAx] rowChart S p d C z)
    (units : Γ ⊢[PRAAx] rightUnits S D p d z) (b : Γ ⊢[PRAAx] companion p t B)
    (s : Γ ⊢[PRAAx] onlyCompanion p M t d B C)
    (a : Γ ⊢[PRAAx] supportedCompanion p M N d A C) :
    Γ ⊢[PRAAx] A ≐ normalized p N (splice p N d t C B) := by
  have u := le_trans Common.one_le_two hp
  have v := splice_hessenberg hp hn (companion_hessenberg chart.andE₁) (companion_hessenberg b)
  have e := (frameInverse_spec (cyclicRows_frame hp v)).andE₂
  have f := reverse_inverse hp (cyclicRows_lt _ _ u) e
  have l := companion_to_hessenberg hp (top_index hn hd) (splice_lt _ _ u hn) v e a.andE₁ a.andE₂.andE₁
  have g := splice_recover hp hn hd ht hm hc chart units b s (conjugate_lt _ _ _ _ u) l
    ((conjugate_support _ _ _ _ hp f e).eqTrans a.andE₂.andE₂)
  exact (conjugate_inverse hp f a.andE₁).eqSymm.eqTrans
    (mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl _) g) (.eqRefl _))

#print axioms normalized_supported
#print axioms normalized_splice_unique

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
