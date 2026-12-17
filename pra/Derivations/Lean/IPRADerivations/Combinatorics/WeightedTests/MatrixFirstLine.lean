import IPRADerivations.Combinatorics.WeightedTests.MatrixRegularAction
import IPRADerivations.Combinatorics.WeightedTests.SpreadFirstBlockList

/-! # Vanishing on inverse images of the first line

Pull the first vector back by the relative index of the origin.
When it belongs to the original line, the translated pairing is
a multiple of the pairing at the origin. There is no need to
divide by the scalar or to assume the modulus prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (scaled subst_scaled dot dot_scaled subst_dot matVec_lt basis_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_mul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A E P inv L : PTm 2} {G q d f z u g j a x y R : PTm n}

private theorem pairing_congr {s t x y : PTm n} (q d : PTm n)
    (hx : Γ ⊢[PRAAx] s ≐ x) (hy : Γ ⊢[PRAAx] t ≐ y) :
    Γ ⊢[PRAAx] rem (dot q d s t) q ≐ rem (dot q d x y) q := by
  refine congrAp2 remF ?_ (.eqRefl q)
  ipra_congr (dot (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl q,.eqRefl d,hx,hy] using [subst_dot]

theorem zero_of_inverse_line (hq : Γ ⊢[PRAAx] le one q)
    (hx : Γ ⊢[PRAAx] lt x (pw q d)) (hy : Γ ⊢[PRAAx] lt y (pw q d))
    (id : Γ ⊢[PRAAx] neutral A q d f z)
    (trA : Γ ⊢[PRAAx] transports inv A A G q d f u z)
    (adj : Γ ⊢[PRAAx] adjointOn A P G q d f z)
    (trE : Γ ⊢[PRAAx] transports inv E P G q d f u z)
    (hg : Γ ⊢[PRAAx] lt g G) (hj : Γ ⊢[PRAAx] lt j f)
    (iso : Γ ⊢[PRAAx] value A E q d zero zero j z x y ≐ zero)
    (line : Γ ⊢[PRAAx] valAt A q d (inst2 inv zero (pairT g u)) j z x ≐ scaled q d x a) :
    Γ ⊢[PRAAx] value A E q d zero g j z x y ≐ zero := by
  have pre := regular_right id trA hg hj hx
  have move := (transports_at trE hg hg hj hy).andE₂
  have e := preserves_pairing (valAt A q d (inst2 inv zero (pairT g u)) j z x) hq adj hg hj
    (matVec_lt E d y (atRow zero j z) hq)
  have base := neutral_at id hj hx
  have iso' := (pairing_congr q d base.eqSymm (.eqRefl (valAt E q d zero j z y))).eqTrans iso
  refine (pairing_congr q d (base.eqTrans pre.eqSymm) move.eqSymm).eqTrans (e.eqTrans ?_)
  refine (pairing_congr q d line (.eqRefl _)).eqTrans ((dot_scaled _ _ _ _ hq).eqTrans ?_)
  exact (rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl (rem a q))
    (iso'.eqTrans (rem_zero q).eqSymm)).eqTrans
      ((congrAp2 remF (mul_zero a) (.eqRefl q)).eqTrans (rem_zero q))

theorem first_zero_of_inverse_line (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d)
    (id : Γ ⊢[PRAAx] neutral A q d f z)
    (trA : Γ ⊢[PRAAx] transports inv A A G q d f u z)
    (adj : Γ ⊢[PRAAx] adjointOn A P G q d f z)
    (trE : Γ ⊢[PRAAx] transports inv E P G q d f u z)
    (hg : Γ ⊢[PRAAx] lt g G) (hj : Γ ⊢[PRAAx] lt j f)
    (iso : Γ ⊢[PRAAx] value A E q d zero zero j z one one ≐ zero)
    (line : Γ ⊢[PRAAx] valAt A q d (inst2 inv zero (pairT g u)) j z one ≐ scaled q d one a) :
    Γ ⊢[PRAAx] value A E q d zero g j z one one ≐ zero := by
  have one_lt : Γ ⊢[PRAAx] lt one (pw q d) :=
    lt_congr (pw_zero q) (.eqRefl _) (basis_lt (j := zero) hq hd)
  exact zero_of_inverse_line (le_trans Common.one_le_two hq) one_lt one_lt id trA adj trE hg hj iso line

def inverseLine (inv A : PTm 2) (q d u j z g : PTm n) :=
  Fm.ex (valAt A (Syn.shift q) (Syn.shift d) (inst2 inv zero (pairT (Syn.shift g) (Syn.shift u)))
      (Syn.shift j) (Syn.shift z) one ≐
    scaled (Syn.shift q) (Syn.shift d) one (var 0))

ipra_subst inverseLine [Syn.shift_subst,Syn.subst_shift,subst_valAt,subst_inst2,subst_pairT,subst_scaled]

def inverseLines (inv A L : PTm 2) (q d u j z R G x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    inverseLine inv A (Syn.shift q) (Syn.shift d) (Syn.shift u) (Syn.shift j)
      (space (Syn.shift q) (Syn.shift d) (Syn.shift z))
      (inst2 (Listing.load L) (var 0) (Listing.data (Syn.shift R) (Syn.shift G) (Syn.shift x))))

ipra_subst inverseLines [Syn.shift_subst,Syn.subst_shift,subst_inverseLine,subst_space,subst_inst2,Listing.subst_data]

theorem zeroList_of_inverse_lines (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d)
    (id : Γ ⊢[PRAAx] neutral A q d f (space q d z))
    (trA : Γ ⊢[PRAAx] transports inv A A G q d f u (space q d z))
    (adj : Γ ⊢[PRAAx] adjointOn A P G q d f (space q d z))
    (trE : Γ ⊢[PRAAx] transports inv E P G q d f u (space q d z))
    (hG : Γ ⊢[PRAAx] le one G) (hj : Γ ⊢[PRAAx] lt j f)
    (iso : Γ ⊢[PRAAx] value A E q d zero zero j (space q d z) one one ≐ zero)
    (lines : Γ ⊢[PRAAx] inverseLines inv A L q d u j z R G x) :
    Γ ⊢[PRAAx] zeroList A E L q d j z R G x := by
  have rows := lines.allOpen
  unfold zeroList
  ipra_enter [hi] with [hq,hd,id,trA,adj,trE,hG,hj,iso] using [subst_neutral,subst_transports,
    subst_adjointOn,subst_space,subst_value,subst_inst2,Listing.subst_data]
  have line := rows.wk.impE hi
  unfold inverseLine at line
  ipra_rcases line as ⟨eq⟩ with [hq,hd,id,trA,adj,trE,hG,hj,iso] using [subst_neutral,subst_transports,
    subst_adjointOn,subst_space,subst_value,subst_inst2,Listing.subst_data,subst_valAt,subst_pairT,subst_scaled]
  exact first_zero_of_inverse_line hq hd id trA adj trE (Listing.load_lt L _ _ _ hG) hj iso eq

#print axioms zero_of_inverse_line
#print axioms first_zero_of_inverse_line
#print axioms zeroList_of_inverse_lines

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
