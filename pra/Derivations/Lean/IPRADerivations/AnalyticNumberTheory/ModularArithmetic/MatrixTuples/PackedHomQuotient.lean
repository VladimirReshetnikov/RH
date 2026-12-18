import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomZero

/-! # Vanishing of maps from an extension to a fixed target

For an upper triangular source, vanishing passes to the quotient.
Vanishing on both diagonal blocks implies vanishing on the extension,
regardless of the upper-right block. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t l D X T W L R : PTm n}

theorem restrict_triangular (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+t)
    (hl : Γ ⊢[PRAAx] lt L (size p m l)) (hr : Γ ⊢[PRAAx] lt R (size p m t))
    (e : Γ ⊢[PRAAx] mul p m m N W (horizontal p m l L R) ≐
      mul p m N N (horizontal p m l L R) (triangular p N l t D X T)) :
    Γ ⊢[PRAAx] (mul p m m l W L ≐ mul p m l l L D) ⋏
      mul p m m t W R ≐ add p m t (mul p m l t L X) (mul p m t t R T) := by
  have h := le_trans Common.one_le_two hp
  exact horizontal_components hp (mul_lt _ _ _ _ _ h) (mul_lt _ _ _ _ _ h)
    (mul_lt _ _ _ _ _ h) (add_lt _ _ _ _ h) ((mul_horizontal _ _ hp hn hl hr).eqSymm.eqTrans
      (e.eqTrans (horizontal_triangular _ _ _ _ hp hn hl)))

private theorem drop_zero (hp : Γ ⊢[PRAAx] le one p) (he : Γ ⊢[PRAAx] L ≐ zero)
    (hr : Γ ⊢[PRAAx] lt R (size p m t)) : Γ ⊢[PRAAx] add p m t L R ≐ R :=
  (add_comm _ _ _ _ hp).eqTrans ((add_eq _ _ _ (.eqRefl _) he).eqTrans (add_zero hp hr))

theorem extend_quotient (D X : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+t)
    (hr : Γ ⊢[PRAAx] lt R (size p m t))
    (e : Γ ⊢[PRAAx] mul p m m t W R ≐ mul p m t t R T) :
    Γ ⊢[PRAAx] mul p m m N W (horizontal p m l zero R) ≐
      mul p m N N (horizontal p m l zero R) (triangular p N l t D X T) := by
  have h := le_trans Common.one_le_two hp
  refine (mul_horizontal _ _ hp hn (zero_lt _ _ h) hr).eqTrans
    (Prf.eqTrans ?_ (horizontal_triangular _ _ _ _ hp hn (zero_lt _ _ h)).eqSymm)
  exact horizontal_eq _ _ _ (zero_intertwines _ _ _ _ h)
    (e.eqTrans (drop_zero h (zero_mul_matrix _ _ _ _ h) (mul_lt _ _ _ _ _ h)).eqSymm)

theorem trivial_quotient (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+t)
    (hz : Γ ⊢[PRAAx] homCount p m N W (triangular p N l t D X T) ≐ one) :
    Γ ⊢[PRAAx] homCount p m t W T ≐ one := by
  have h := le_trans Common.one_le_two hp
  refine trivial_of_zero h ?_
  ipra_enter [hr,e] with [hp,h,hn,hz] using [subst_size,subst_mul,subst_homCount,subst_triangular]
  have a := zero_of_trivial h hz (horizontal_lt hn (zero_lt _ _ h) hr) (extend_quotient _ _ hp hn hr e)
  exact (horizontal_last hp hn (zero_lt _ _ h) hr).eqSymm.eqTrans
    ((mul_eq _ _ _ _ a (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ h))

theorem trivial_extension (X : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+t)
    (ha : Γ ⊢[PRAAx] homCount p m l W D ≐ one)
    (hb : Γ ⊢[PRAAx] homCount p m t W T ≐ one) :
    Γ ⊢[PRAAx] homCount p m N W (triangular p N l t D X T) ≐ one := by
  have h := le_trans Common.one_le_two hp
  refine trivial_of_zero h ?_
  ipra_enter [hv,e] with [hp,h,hn,ha,hb] using [subst_size,subst_mul,subst_homCount,subst_triangular]
  have a := horizontal_parts h hn hv
  have b := restrict_triangular hp hn a.andE₁ a.andE₂.andE₁
    ((mul_eq _ _ _ _ (.eqRefl _) a.andE₂.andE₂).eqTrans
      (e.eqTrans (mul_eq _ _ _ _ a.andE₂.andE₂.eqSymm (.eqRefl _))))
  have u := zero_of_trivial h ha a.andE₁ b.andE₁
  have v := zero_of_trivial h hb a.andE₂.andE₁ (b.andE₂.eqTrans (drop_zero h
    ((mul_eq _ _ _ _ u (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ h)) (mul_lt _ _ _ _ _ h)))
  exact a.andE₂.andE₂.eqSymm.eqTrans ((horizontal_eq _ _ _ u v).eqTrans (horizontal_zero _ _ _))

#print axioms trivial_quotient
#print axioms trivial_extension

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
