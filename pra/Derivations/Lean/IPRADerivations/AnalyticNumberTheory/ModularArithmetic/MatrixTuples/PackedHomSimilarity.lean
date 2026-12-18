import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomSupport

/-! # Intertwiners and support under a change of coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t l T D U L : PTm n}

theorem homCount_le_of_split (d C : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt U (size p t l))
    (hl : Γ ⊢[PRAAx] mul p l t l L U ≐ unit p l)
    (e : Γ ⊢[PRAAx] mul p t t l T U ≐ mul p t l l U D) :
    Γ ⊢[PRAAx] le (homCount p l d D C) (homCount p t d T C) :=
  le_congr (inside_count _ _ hp hu hl e) (.eqRefl _) (le_of_eq_add (hom_partition _ _ _ _ _ _))

theorem homCount_similarity (d C : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt U (size p t l)) (hv : Γ ⊢[PRAAx] lt L (size p l t))
    (a : Γ ⊢[PRAAx] mul p l t l L U ≐ unit p l)
    (b : Γ ⊢[PRAAx] mul p t l t U L ≐ unit p t)
    (e : Γ ⊢[PRAAx] mul p t t l T U ≐ mul p t l l U D)
    (f : Γ ⊢[PRAAx] mul p l l t D L ≐ mul p l t t L T) :
    Γ ⊢[PRAAx] homCount p l d D C ≐ homCount p t d T C :=
  le_antisymm (homCount_le_of_split _ _ hp hu a e) (homCount_le_of_split _ _ hp hv b f)

theorem homSupport_of_quotient {d C : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] mul p t l t U L ≐ unit p t)
    (e : Γ ⊢[PRAAx] mul p t t l T U ≐ mul p t l l U D)
    (h : Γ ⊢[PRAAx] homSupport p N l d D C ≐ one) :
    Γ ⊢[PRAAx] homSupport p N t d T C ≐ one := by
  have a := le_trans Common.one_le_two hp
  refine homSupport_intro ?_
  ipra_enter [hm] with [hp,b,e,h,a] using [subst_homSupport,subst_testTargets,subst_mul,subst_unit]
  have k := homSupport_dimension h hm
  refine testTargets_intro ?_
  ipra_enter [hw,eq] with [hp,b,e,k,a] using [subst_homCount,subst_testTargets,subst_size,subst_mul,subst_unit]
  have z := testTargets_at k hw eq
  refine trivial_of_zero a ?_
  ipra_enter [hv,f] with [hp,b,e,z,a] using [subst_homCount,subst_mul,subst_unit,subst_size]
  have y := zero_of_trivial a z (mul_lt _ _ _ _ _ a) (intertwines_comp a f e)
  refine (mul_unit hp hv).eqSymm.eqTrans ((mul_eq _ _ _ _ (.eqRefl _) b.eqSymm).eqTrans ?_)
  exact (mul_assoc _ _ _ _ _ _ _ a).eqSymm.eqTrans
    ((mul_eq _ _ _ _ y (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ a))

theorem homSupport_similarity (N d C : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] mul p l t l L U ≐ unit p l)
    (b : Γ ⊢[PRAAx] mul p t l t U L ≐ unit p t)
    (e : Γ ⊢[PRAAx] mul p t t l T U ≐ mul p t l l U D)
    (f : Γ ⊢[PRAAx] mul p l l t D L ≐ mul p l t t L T) :
    Γ ⊢[PRAAx] homSupport p N l d D C ≐ homSupport p N t d T C := by
  ipra_cases (homSupport_cases p N l d D C) as [off,on] with [hp,a,b,e,f]
  · ipra_cases (homSupport_cases p N t d T C) as [zero,one] with [hp,a,f,off]
    · exact off.eqTrans zero.eqSymm
    exact Foundations.BoundedReflection.one_ne_zero _
      ((homSupport_of_quotient hp a f one).eqSymm.eqTrans off)
  exact on.eqTrans (homSupport_of_quotient hp b e on).eqSymm

#print axioms homCount_similarity
#print axioms homSupport_similarity

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
