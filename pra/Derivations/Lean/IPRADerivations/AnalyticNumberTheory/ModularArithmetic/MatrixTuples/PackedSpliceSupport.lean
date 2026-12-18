import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSpliceHead
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionSupport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSupportExtension

/-! # Recovering a supported splice from all but the last row -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p M N d t A B C z : PTm n}

variable {S D : PTm 2}

theorem supported_splice (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hd : Γ ⊢[PRAAx] le one d)
    (ht : Γ ⊢[PRAAx] le one t) (hm : Γ ⊢[PRAAx] le N M)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) (chart : Γ ⊢[PRAAx] rowChart S p d C z)
    (units : Γ ⊢[PRAAx] rightUnits S D p d z) (b : Γ ⊢[PRAAx] companion p t B)
    (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (h : Γ ⊢[PRAAx] sameHead p N A (splice p N d t C B))
    (w : Γ ⊢[PRAAx] homSupport p M N d A C ≐ one) :
    Γ ⊢[PRAAx] A ≐ splice p N d t C (finalBlock p N d t A) := by
  have u := le_trans Common.one_le_two hp
  have v := splice_hessenberg hp hn (companion_hessenberg chart.andE₁) (companion_hessenberg b)
  have r := first_inclusion_mul hp hn hc
  have f := hessenberg_map hp (top_index hn hd) hd h v chart units (first_inclusion_row u hn hd)
    ((horizontal_first _ hp hn (vertical_lt _ _ _ u hn)).eqTrans r.eqSymm)
    (homSupport_nontrivial hp w (top_index hn hd) hm ha)
  have e := horizontal_parts u hn ha
  refine e.andE₂.andE₂.eqSymm.eqTrans (horizontal_eq _ _ _ ?_ ?_)
  · exact (horizontal_first _ hp hn e.andE₁).eqSymm.eqTrans
      ((mul_eq _ _ _ _ e.andE₂.andE₂ (.eqRefl _)).eqTrans (f.eqTrans r))
  exact (vertical_parts u hn e.andE₂.andE₁).eqSymm.eqTrans
    (vertical_eq _ _ _ _ (splice_upperPart u hn ht ha h) (.eqRefl _))

theorem splice_supported (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (h : Γ ⊢[PRAAx] homSupport p M t d B C ≐ one) :
    Γ ⊢[PRAAx] homSupport p M N d (splice p N d t C B) C ≐ one :=
  homSupport_extension _ hp hn (homSupport_self _ _ _ _) h

theorem final_support (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t)
    (h : Γ ⊢[PRAAx] A ≐ splice p N d t C B)
    (w : Γ ⊢[PRAAx] homSupport p M N d A C ≐ one) :
    Γ ⊢[PRAAx] homSupport p M t d B C ≐ one := by
  ipra_rw [h] at w using [subst_homSupport]
  exact homSupport_quotient hp hn w

#print axioms supported_splice
#print axioms splice_supported
#print axioms final_support

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
