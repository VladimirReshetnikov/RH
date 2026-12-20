import IPRADerivations.Analysis.Polynomials.RootFinding.GaussianRootAlgebra

/-! # Polynomial identities for Gaussian integers

`ipra_gauss_ring` proves equality of Gaussian values, signed coordinates,
or natural expressions involving squared norms. It evaluates the coordinates
and applies `ring1` in the same ring used by `ipra_ring`.
Use `ipra_gauss_ring [numerator, denominator]` to expand local definitions.
For rational operations and representation hypotheses, use the solvers
in `GaussianFieldTactics`.
-/

namespace LeanProofs.IPRA.Analysis

open GaussianRootAlgebra
open ComplexLogarithmRemainder

syntax "ipra_gauss_ring" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_gauss_ring) => `(tactic| ipra_gauss_ring [])
  | `(tactic| ipra_gauss_ring [$ls,*]) =>
    `(tactic| (
      (first | apply equal_of_values | apply ZT.derive | apply deriveNat) <;>
      simp only [$ls,*, normSq_eval, eval_re_code, eval_im_code,
        re_add, im_add, re_sub, im_sub, re_mul, im_mul, re_neg, im_neg,
        re_scale, im_scale, re_zero, im_zero, re_one, im_one,
        ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_sub, ZT.toZ_sq, ZT.toZ_ofNat,
        ZT.toZ_natLit, ZT.toZ_var2, Q.mk_add, Q.mk_mul, Q.mk_succ, Q.mk_zero,
        Q.mk_one, Q.mk_num, map_add, map_mul, map_one, map_zero, map_natCast] <;>
      ring1))

end LeanProofs.IPRA.Analysis
