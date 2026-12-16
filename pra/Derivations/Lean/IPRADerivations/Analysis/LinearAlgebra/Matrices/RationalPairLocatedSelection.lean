import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairLocated
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairLocatedRows

/-! # Cover each piece from a table of verified sizes and index locations -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra
open RationalMetricTraceInequalities (hsInner subst_hsInner)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : PairData} {mixed : Bool} {tag X g : PTm 2}
variable {H s N M K P t J x z y v i j k m mask : PTm n}

def allowed (mixed : Bool) (j : PTm n) :=
  if mixed then (zero : PTm n) ≐ zero else neg (j ≐ zero)

theorem subst_allowed {r : ℕ} (σ : Fin n → PTm r) (mixed : Bool) (j : PTm n) :
    (allowed mixed j).subst σ = allowed mixed (Syn.subst σ j) := by
  cases mixed <;> simp [allowed,Fm.subst,neg]

theorem at_piece (check : Γ ⊢[PRAAx] p.verified X H s J P t x y)
    (rows : Γ ⊢[PRAAx] p.routes mixed tag X H s N J x z y i)
    (ok : Γ ⊢[PRAAx] allowed mixed j)
    (hk : Γ ⊢[PRAAx] lt k N) (hm : Γ ⊢[PRAAx] lt m N)
    (left : Γ ⊢[PRAAx] active mixed (inst2 tag k (pairT i z)) j)
    (right : Γ ⊢[PRAAx] inst2 tag m (pairT i z) ≐ j) :
    Γ ⊢[PRAAx] p.witness H (inst2 X k (pairT i y)) (inst2 X m (pairT i y)) s P t J x i j k m := by
  have test := routed_at rows hk hm
  dsimp only [routed] at test
  ipra_rw [right] at test using [subst_required,subst_located]
  have need : Γ ⊢[PRAAx] required mixed (inst2 tag k (pairT i z)) j := by
    cases mixed
    · exact .andI left ok
    exact left
  exact (test.impE need).orE (.orI₁ .hyp0) (witness_of_location check.wk .hyp0)

theorem cover_piece (check : Γ ⊢[PRAAx] p.verified X H s J P t x y)
    (rows : Γ ⊢[PRAAx] neg (mask ≐ zero) ⟶ p.routes mixed tag X H s N J x z y i)
    (bound : Γ ⊢[PRAAx] le mask one) (ok : Γ ⊢[PRAAx] allowed mixed j) :
    Γ ⊢[PRAAx] p.covered mixed tag X H s N P t mask J x (pairT i z) (pairT i y) i j := by
  unfold covered
  ipra_enter [hk] with [check,rows,bound,ok] using [subst_verified,subst_routes,subst_allowed,subst_hits,subst_pairT]
  unfold hits
  ipra_enter [hm,left,right] with [check,rows,bound,ok,hk] using
    [subst_active,subst_allowed,subst_witness,subst_verified,subst_routes,subst_inst2,subst_pairT]
  refine .orE (eq_or_ne _ zero) (.orI₁ .hyp0) (.orI₂ (.andI bound.wk ?_))
  exact at_piece check.wk (rows.wk.impE .hyp0) ok.wk hk.wk hm.wk left.wk right.wk

theorem select_pieces (K : PTm n) (check : Γ ⊢[PRAAx] p.verified X H s J P t x y)
    (rows : Γ ⊢[PRAAx] neg (mask ≐ zero) ⟶ p.routes mixed tag X H s N J x z y i)
    (bound : Γ ⊢[PRAAx] le mask one) :
    Γ ⊢[PRAAx] p.pieces mixed tag X H s N K J P t x z y i mask := by
  unfold pieces
  cases mixed
  · ipra_enter [_hj,ne] with [check,rows,bound] using [subst_verified,subst_routes,subst_covered]
    exact cover_piece check rows bound ne
  · ipra_enter [_hj] with [check,rows,bound] using [subst_verified,subst_routes,subst_covered]
    exact cover_piece check rows bound (.eqRefl _)

theorem select_routes (K : PTm n) (check : Γ ⊢[PRAAx] p.verified X H s J P t x y)
    (rows : Γ ⊢[PRAAx] p.routing mixed tag X g H s N M J x z y v)
    (mask : Γ ⊢[PRAAx] Fm.all (le (inst2 g (var 0) (Syn.shift v)) one)) :
    Γ ⊢[PRAAx] p.selection mixed tag X g H s N M K J P t x z y v := by
  unfold selection
  ipra_enter [hi] with [check] using [subst_verified,subst_inst2,subst_pairT]
  exact select_pieces _ check (rows.allOpen.wk.impE hi) mask.allOpen.wk

#print axioms select_routes

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
