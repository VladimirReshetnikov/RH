import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSupportExtension
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvesterInverse

/-! # Hom support passes to the invariant subspace

For an upper triangular source, a map from the first block extends to
the whole matrix whenever no nonzero map from the quotient exists.
Solve the Sylvester equation on the second block. Thus vanishing on
the extension implies vanishing on each diagonal block separately. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N l t m d s D X T W C L : PTm n}

def liftRight (p m l t W T L X : PTm n) :=
  solveSylvester p m t W T (sub p m t zero (mul p m l t L X))

theorem liftRight_spec (X : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] homCount p m t W T ≐ one) (L l : PTm n) :
    let R := liftRight p m l t W T L X
    Γ ⊢[PRAAx] lt R (size p m t) ⋏
      mul p m m t W R ≐ add p m t (mul p m l t L X) (mul p m t t R T) := by
  intro R
  let Z := mul p m l t L X
  let Y := sub p m t zero Z
  have hy := sub_lt m t zero Z hp
  have e := solveSylvester_equation hp h hy
  refine .andI (solveSylvester_spec hp h hy).andE₁ (Prf.eqSymm ?_)
  refine (add_comm _ _ _ _ hp).eqTrans ((add_eq _ _ _ e.eqSymm (.eqRefl Z)).eqTrans ?_)
  refine (add_assoc _ _ _ _ _ hp).eqTrans ?_
  have z := (add_comm m t Y Z hp).eqTrans (add_sub_left Z hp (zero_lt _ _ hp))
  exact (add_eq _ _ _ (.eqRefl _) z).eqTrans (add_zero hp (mul_lt _ _ _ _ _ hp))

theorem extend_submodule (X : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+t)
    (h : Γ ⊢[PRAAx] homCount p m t W T ≐ one) (hl : Γ ⊢[PRAAx] lt L (size p m l))
    (e : Γ ⊢[PRAAx] mul p m m l W L ≐ mul p m l l L D) :
    let R := liftRight p m l t W T L X
    Γ ⊢[PRAAx] mul p m m N W (horizontal p m l L R) ≐
      mul p m N N (horizontal p m l L R) (triangular p N l t D X T) := by
  have b := liftRight_spec X (le_trans Common.one_le_two hp) h L l
  exact (mul_horizontal _ _ hp hn hl b.andE₁).eqTrans ((horizontal_eq _ _ _ e b.andE₂).eqTrans
    (horizontal_triangular _ _ _ _ hp hn hl).eqSymm)

theorem trivial_submodule (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+t)
    (hz : Γ ⊢[PRAAx] homCount p m N W (triangular p N l t D X T) ≐ one) :
    Γ ⊢[PRAAx] homCount p m l W D ≐ one := by
  have h := le_trans Common.one_le_two hp
  refine trivial_of_zero h ?_
  ipra_enter [hl,e] with [hp,h,hn,hz] using [subst_size,subst_mul,subst_homCount,subst_triangular]
  have q := trivial_quotient hp hn hz
  have ext := extend_submodule (Syn.shift X) hp hn q hl e
  have a := zero_of_trivial h hz (horizontal_lt hn hl (liftRight_spec _ h q _ _).andE₁) ext
  exact (horizontal_first _ hp hn hl).eqSymm.eqTrans
    ((mul_eq _ _ _ _ a (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ h))

theorem homSupport_submodule (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+t)
    (h : Γ ⊢[PRAAx] homSupport p s N d (triangular p N l t D X T) C ≐ one) :
    Γ ⊢[PRAAx] homSupport p s l d D C ≐ one := by
  refine homSupport_intro ?_
  ipra_enter [hm] with [hp,hn,h] using [subst_testTargets,subst_homSupport,subst_triangular]
  have a := homSupport_dimension h hm
  refine testTargets_intro ?_
  ipra_enter [hw,e] with [hp,hn,a] using [subst_size,subst_homCount,subst_testTargets,subst_triangular]
  exact trivial_submodule hp hn (testTargets_at a hw e)

#print axioms liftRight_spec
#print axioms extend_submodule
#print axioms trivial_submodule
#print axioms homSupport_submodule

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
