import TwoTrees
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut thms := 0
  let mut mods := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless (`TwoTrees).isPrefixOf mod do continue
    mods := mods + 1
    for name in md.constNames do
      let some info := env.find? name | throwError "missing {name}"
      if info.isUnsafe then continue
      if info matches .thmInfo _ then thms := thms + 1
      count := count + 1
      for ax in (← collectAxioms name) do
        unless allowed.contains ax do throwError "{name} uses unexpected dependency {ax}"
  if thms == 0 then throwError "no project theorems found"
  logInfo m!"Checked {count} safe declarations ({thms} theorems) in {mods} TwoTrees modules."
