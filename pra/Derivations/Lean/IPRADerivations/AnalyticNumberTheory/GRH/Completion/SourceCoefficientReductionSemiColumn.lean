import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiDerivation

/-!
# The column-raising derivation of one colour, and derivations that kill both factors

For a radix `b`, a list `Rc` of row colours, a colour `τ` and a column ordinal `k`, the
column-raising derivation `E = Σ_{a < q, Rc[a] = τ} x_{a,k} ∂/∂x_{a,k+1}` is the family of
`SourceCoefficientReductionSemiDerivation` with the parameter `columnData b Rc τ k` and the programs

* `colourBody`: the scalar of the bit `eqb Rc[a] τ` (`colour_body_at`);
* `labelBody`: the label `pairT a (k + 1)` of the differentiated variable (`label_body_at`);
* `shiftBody`: the shift `b ^ pairT a (k + 1) - b ^ pairT a k` of the degree (`shift_body_at`).

`columnRaising C N b Rc τ k q d` is the coefficient of degree `d` of `E` applied to the buffer `C` of
horizon `N`, and `columnDerived C N b Rc τ k q` is the buffer of these coefficients. Condition (R) of
the class of `SourceCoefficientReductionSemiEuler` for the colour `τ` and the column `k` is
`rowVanishes (columnDerived C N b Rc τ k q) N`.

Proved, for arbitrary terms in an arbitrary context:

* `column_shifts_below`: the shifts of this family are below the powers of its labels, so the first
  hypothesis of the Leibniz rule holds;
* `convolution_zero_left`, `convolution_zero_right`: a Cauchy sum with a factor all of whose
  coefficients are zero (`rowVanishes`) is zero;
* `derivation_kills_product`: for an arbitrary family, under the two hypotheses of the Leibniz rule,
  if the derivation kills `P` and kills `Q`, the coefficient of the derivation applied to the product
  of `P` and `Q` is zero at the degree `d`;
* `column_raising_kills_product`: the same for the column-raising derivation, at a positive radix,
  with the digit hypothesis `familySplits` as the only hypothesis besides the two vanishing
  statements.

The digit hypothesis is not proved here. That the column-raising derivation kills the minor of a
filling column is not proved here.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiColumn

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision
  (qzero_canonical qadd_congr qmul_congr qmul_zero_left qmul_zero_right qzero_add)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_outside data)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution (degreeConvolution)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open SourceCoefficientReductionSemiDerivation
  (term_right_weight term_left_weight raisingSum derivedRow productSum shiftsBelow familySplits
    derivation_convolution)
open SourceCoefficientReductionSignedScalar (signed)

open private degreeBody degree_body_at from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Buffers without coefficients -/

/-- Every coefficient of the buffer `X` of horizon `N` is zero. -/
def rowVanishes (X N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift N)) ⟶ exponentCoefficient (Syn.shift X) (Syn.shift N) (var 0) ≐ qzero)

ipra_subst rowVanishes [subst_up_shift']

/-- Read `rowVanishes` at a degree; above the horizon the coefficient is zero anyway. -/
theorem vanishes_at (X N e : PTm n) (h : Γ ⊢[PRAAx] rowVanishes X N) :
    Γ ⊢[PRAAx] exponentCoefficient X N e ≐ qzero := by
  refine .orE (lt_or_le N e) (exponent_outside X N e Prf.hyp0) ?_
  have h' : le e N :: Γ ⊢[PRAAx] rowVanishes X N := h.wk
  ipra_elim h' at e with [Order.lt_succ_of_le Prf.hyp0] using [rowVanishes]

/-- The Cauchy sum of a buffer without coefficients and a second buffer is zero. -/
theorem convolution_zero_left (Z Q N M d : PTm n) (h : Γ ⊢[PRAAx] rowVanishes Z N) :
    Γ ⊢[PRAAx] degreeConvolution Z Q N M d ≐ qzero := by
  refine sum_zero_of_terms degreeBody (succ N) (data Z Q N M d) ?_
  unfold zeroTerms
  ipra_enter [hi] with [h]
  exact (degree_body_at _ _ _ _ _ (var 0)).eqTrans
    ((term_right_weight _ _ _ _ _ (var 0) (Order.le_of_lt_succ hi)).eqTrans
      ((qmul_congr (vanishes_at _ _ (var 0) h) (.eqRefl _)).eqTrans (qmul_zero_left _)))

/-- The Cauchy sum of a buffer and a buffer without coefficients is zero. -/
theorem convolution_zero_right (P Z N M d : PTm n) (h : Γ ⊢[PRAAx] rowVanishes Z M) :
    Γ ⊢[PRAAx] degreeConvolution P Z N M d ≐ qzero := by
  refine sum_zero_of_terms degreeBody (succ N) (data P Z N M d) ?_
  unfold zeroTerms
  ipra_enter [hi] with [h]
  exact (degree_body_at _ _ _ _ _ (var 0)).eqTrans
    ((term_left_weight _ _ _ _ _ (var 0)).eqTrans
      ((qmul_congr (.eqRefl _) (vanishes_at _ _ _ h)).eqTrans (qmul_zero_right _)))

/-! ## A derivation that kills both factors kills the product -/

/-- For a finite sum of derivations `c_a · x_{l'_a} ∂/∂x_{l_a}` at a positive radix, under the two
hypotheses of the Leibniz rule: if the derivation of `P` and the derivation of `Q` have no
coefficients, the coefficient of degree `d` of the derivation applied to the product of `P` and `Q`
is zero. -/
theorem derivation_kills_product (cB lB dB : PTm 2) (P Q N M b y K d : PTm n)
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (shifts : Γ ⊢[PRAAx] shiftsBelow lB dB b y K)
    (splits : Γ ⊢[PRAAx] familySplits lB dB P Q N M b y K d)
    (hP : Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB P N b y K) N)
    (hQ : Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB Q M b y K) M) :
    Γ ⊢[PRAAx] productSum cB lB dB P Q N M b y K d ≐ qzero :=
  (derivation_convolution cB lB dB P Q N M b y K d hb shifts splits).eqTrans
    ((qadd_congr (convolution_zero_left _ Q N M d hP) (convolution_zero_right P _ N M d hQ)).eqTrans
      (qzero_add _ qzero_canonical))

/-! ## The column-raising derivation of one colour -/

/-- The parameter of the family: the radix, the row colours, the colour and the column ordinal. -/
def columnData (b Rc τ k : PTm n) : PTm n := pairT b (pairT Rc (pairT τ k))

ipra_subst columnData

/-- The scalar of the row `a`: one if the row has the colour `τ`, zero otherwise. -/
def colourBody : PTm 2 :=
  signed (eqb (entry (fstT (sndT (var 1))) (var 0)) (fstT (sndT (sndT (var 1))))) zero

/-- The label of the differentiated variable of the row `a`: the pair of `a` and `k + 1`. -/
def labelBody : PTm 2 := pairT (var 0) (succ (sndT (sndT (sndT (var 1)))))

/-- The shift of the degree in the row `a`: `b ^ pairT a (k + 1) - b ^ pairT a k`. -/
def shiftBody : PTm 2 :=
  monus (pw (fstT (var 1)) (pairT (var 0) (succ (sndT (sndT (sndT (var 1)))))))
    (pw (fstT (var 1)) (pairT (var 0) (sndT (sndT (sndT (var 1))))))

theorem colour_body_at (b Rc τ k a : PTm n) :
    Γ ⊢[PRAAx] inst2 colourBody a (columnData b Rc τ k) ≐ signed (eqb (entry Rc a) τ) zero := by
  simp [colourBody, columnData, inst2]
  have t1 := snd_pair (Γ := Γ) b (pairT Rc (pairT τ k))
  ipra_congr (signed (eqb (entry (var 0) (var 2)) (var 1)) zero : PTm 3) with [t1.fstE, t1.sndE.fstE, .eqRefl a]

theorem label_body_at (b Rc τ k a : PTm n) :
    Γ ⊢[PRAAx] inst2 labelBody a (columnData b Rc τ k) ≐ pairT a (succ k) := by
  simp [labelBody, columnData, inst2]
  exact congrPairT (.eqRefl a) (congrSucc (snd_pair b (pairT Rc (pairT τ k))).sndE.sndE)

theorem shift_body_at (b Rc τ k a : PTm n) :
    Γ ⊢[PRAAx] inst2 shiftBody a (columnData b Rc τ k) ≐
      monus (pw b (pairT a (succ k))) (pw b (pairT a k)) := by
  simp [shiftBody, columnData, inst2]
  have t1 := snd_pair (Γ := Γ) b (pairT Rc (pairT τ k))
  ipra_congr (monus (pw (var 0) (pairT (var 2) (succ (var 1)))) (pw (var 0) (pairT (var 2) (var 1))) : PTm 3)
    with [fst_pair b (pairT Rc (pairT τ k)), t1.sndE.sndE, .eqRefl a]

/-- The shift of every row is at most the power of its label. -/
theorem column_shifts_below (b Rc τ k K : PTm n) :
    Γ ⊢[PRAAx] shiftsBelow labelBody shiftBody b (columnData b Rc τ k) K := by
  unfold shiftsBelow
  ipra_enter [ha]
  exact le_congr (shift_body_at _ _ _ _ (var 0)).eqSymm
    (congrPw (.eqRefl _) (label_body_at _ _ _ _ (var 0))).eqSymm (Common.monus_le_self _ _)

/-- The coefficient of degree `d` of the column-raising derivation of the colour `τ` and the column
`k`, over the rows below `q`, applied to the buffer `C` of horizon `N`. -/
def columnRaising (C N b Rc τ k q d : PTm n) : PTm n :=
  raisingSum colourBody labelBody shiftBody C N b (columnData b Rc τ k) q d

/-- The buffer of horizon `N` of the column-raising derivation applied to `C`. -/
def columnDerived (C N b Rc τ k q : PTm n) : PTm n :=
  derivedRow colourBody labelBody shiftBody C N b (columnData b Rc τ k) q

/-- At a positive radix, if the column-raising derivation kills `P` and kills `Q` and the digit
hypothesis of the product rule holds for every row below `q`, the coefficient of degree `d` of the
derivation applied to the product of `P` and `Q` is zero. -/
theorem column_raising_kills_product (P Q N M b Rc τ k q d : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (splits : Γ ⊢[PRAAx] familySplits labelBody shiftBody P Q N M b (columnData b Rc τ k) q d)
    (hP : Γ ⊢[PRAAx] rowVanishes (columnDerived P N b Rc τ k q) N)
    (hQ : Γ ⊢[PRAAx] rowVanishes (columnDerived Q M b Rc τ k q) M) :
    Γ ⊢[PRAAx] productSum colourBody labelBody shiftBody P Q N M b (columnData b Rc τ k) q d ≐ qzero :=
  derivation_kills_product colourBody labelBody shiftBody P Q N M b (columnData b Rc τ k) q d hb
    (column_shifts_below b Rc τ k q) splits hP hQ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiColumn
