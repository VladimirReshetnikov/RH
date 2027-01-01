import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFixedColumns
import IPRADerivations.Core.Chain

/-! # Linear maps between two spaces of fixed vectors

The test Q A P = A P suffices whenever the input is fixed by P.
It also survives scaling and composition. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFixedColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra (matScale subst_matScale rightMap_scale_left matScale_congr)
open SpreadMatrixTrace (same subst_same pre assoc chain flip)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B P Q R V m k r t : PTm n}

def carries (A P Q k m : PTm n) :=
  let Y := rightMap A P k m m
  same (rightMap Q Y k k m) Y k m

ipra_subst carries [subst_same,subst_rightMap]

theorem carries_target (e : Γ ⊢[PRAAx] R ≐ Q) (w : Γ ⊢[PRAAx] t ≐ k)
    (a : Γ ⊢[PRAAx] carries A P Q k m) :
    Γ ⊢[PRAAx] carries A P R t m := by
  ipra_rw [e,w] using [subst_carries]
  exact a

theorem fixed_transfer (a : Γ ⊢[PRAAx] carries A P Q k m)
    (v : Γ ⊢[PRAAx] same (rightMap P V m m r) V m r) :
    let Y := rightMap A V k m r
    Γ ⊢[PRAAx] same (rightMap Q Y k k r) Y k r := by
  have e := chain (assoc A P V k m m r) (pre A k v)
  exact ipra_chain chain with flip [← pre Q k e,fixed_product V r a,e]

theorem carries_of_commute (idemp : Γ ⊢[PRAAx] same (rightMap P P k k k) P k k)
    (comm : Γ ⊢[PRAAx] rightMap P A k k k ≐ rightMap A P k k k) :
    Γ ⊢[PRAAx] carries A P P k k := by
  have e := assoc (Γ := Γ) P A P k k k k
  ipra_rw [comm] at e using [subst_same,subst_rightMap]
  exact ipra_chain chain with flip [← e,assoc A P P k k k k,pre A k idemp]

theorem carries_scale (c : PTm n) (a : Γ ⊢[PRAAx] carries A P Q k m) :
    Γ ⊢[PRAAx] carries (matScale c A k m) P Q k m := by
  have e := rightMap_scale_left (Γ := Γ) c A P k m m
  exact ipra_chain chain with flip [pre Q k e,fixed_scale c a,← e]

theorem carries_comp (b : Γ ⊢[PRAAx] carries B Q R t k)
    (a : Γ ⊢[PRAAx] carries A P Q k m) :
    Γ ⊢[PRAAx] carries (rightMap B A t k m) P R t m := by
  have e := assoc (Γ := Γ) B A P t k m m
  exact ipra_chain chain with flip [pre R t e,fixed_transfer b a,← e]

#print axioms subst_carries
#print axioms carries_target
#print axioms fixed_transfer
#print axioms carries_of_commute
#print axioms carries_scale
#print axioms carries_comp

end LeanProofs.IPRA.Analysis.GaussianFixedColumns
