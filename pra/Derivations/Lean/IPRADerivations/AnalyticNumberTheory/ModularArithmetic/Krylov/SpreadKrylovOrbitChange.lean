import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovOrbit

/-! A relative matrix transports every column of a computed
orbit once the two coordinate readers agree after composition.
This only needs a matrix identity at the two keys. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def composes (R U : PTm 3) (p N s x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      rem (inst3 U (var 1) (var 0) (Syn.shift (Syn.shift x))) (Syn.shift (Syn.shift p)) ≐
      rem (dot (rowB R) (colB U) (Syn.shift (Syn.shift N))
        (pairT (var 1) (Syn.shift (Syn.shift x)))
        (pairT (var 0) (Syn.shift (Syn.shift s)))) (Syn.shift (Syn.shift p))))

ipra_subst composes [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2,subst_inst3]

theorem composition_image (R U : PTm 3) (v b : PTm 2) (p N s x y t u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (mat : Γ ⊢[PRAAx] composes R U p N s x)
    (src : Γ ⊢[PRAAx] image U v b p N s y t) (dst : Γ ⊢[PRAAx] image U v b p N x y u) :
    Γ ⊢[PRAAx] image R b b p N x t u := by
  unfold image
  ipra_enter [hi] with [hp,src] using [subst_image,subst_dot]
  have row := mat.allOpen.wk.impE hi
  refine (dst.allOpen.wk.impE hi).eqTrans (Prf.eqTrans ?_
    (expand_image U (rowB R) v b _ _ _ _ _ _ hp src).eqSymm)
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hj] with [hp] using [subst_state]
  ipra_rw [mixed_at,row_at,left_at] using [subst_dot,subst_inst2]
  refine rem_mul_congr (Common.pos_of_two_le hp) ?_ (.eqRefl _)
  have eq := row.allOpen.wk.impE Prf.hyp0
  simpa only [List.map_cons,List.map_map,Fm.shift,Syn.shift,subst_lt,Syn.subst_var,
    show (0 : Fin (n+1)).succ = 1 by rfl] using eq

theorem relative_coordinates (R U : PTm 3) (v : PTm 2) (p N L q a i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (mat : Γ ⊢[PRAAx] composes R U p N (pairT a (args p N L q)) (pairT i (args p N L q))) :
    let z := args p N L q
    Γ ⊢[PRAAx] coordinates R (orbit U v) (orbit U v) p N L (pairT a z) (pairT i z) := by
  have first := orbit_coordinates (Γ := Γ) U v p N L q a
  have last := orbit_coordinates (Γ := Γ) U v p N L q i
  unfold coordinates
  ipra_enter [ht] with [hp,mat,first,last] using [subst_args,subst_image,subst_composes,subst_coordinates]
  exact composition_image R U v _ _ _ _ _ _ _ _ hp mat
    (coords_at _ _ _ _ _ _ _ _ _ first ht) (coords_at _ _ _ _ _ _ _ _ _ last ht)

#print axioms composition_image
#print axioms relative_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
