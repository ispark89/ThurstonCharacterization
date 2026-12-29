/-
Copyright (c) 2026 Insung Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Insung Park
-/

import Lean
import DouadyHubbard.Main

open Lean
-- Traverse the imported proof bodies directly. Imported axiom lists may
-- be cached in downstream oleans that predate the proof of MRMT.
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).checked.get
  let mut todo := #[``DouadyHubbard.theorem_1]
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | throwError "missing declaration {c}"
    if let .axiomInfo _ := info then axs := axs.insert c
    for d in info.getUsedConstantsAsSet do
      if !seen.contains d then todo := todo.push d
  unless seen.contains ``Quasiconformal.measurable_riemann_mapping do
    throwError "MRMT dependency not reached"
  logInfo m!"DouadyHubbard.theorem_1 uses {seen.size} declarations including MRMT. Axioms: {axs.toList}"
  unless axs.toList.length == 3 && [``propext, ``Classical.choice, ``Quot.sound].all axs.contains do
    throwError "unexpected axiom set"
