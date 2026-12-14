"""Isolated compatibility experiment on the unmodified Apache-2.0 source.
Run in the current project's lake environment, not in the upstream project's old toolchain.
"""
import os,re,subprocess,sys,time
from pathlib import Path
root=Path(sys.argv[1]).resolve()
out=root/'.compat-lean436'
out.mkdir(exist_ok=True)
ordered={}
def visit(mod):
 if mod in ordered:return
 f=root/(mod.replace('.','/')+'.lean')
 for dep in re.findall(r'(?m)^\s*(?:public |private |meta )?import\s+([A-Za-z0-9_.]+)',f.read_text()):
  if dep.startswith('HayesCharacters.'):visit(dep)
 ordered[mod]=f
for m in ('HayesCharacters.ProductTowerDomain','HayesCharacters.MovedTowerDomainDescent','HayesCharacters.MovedTowerPointBoundBridge'):
 visit(m)
env=os.environ.copy()
env['LEAN_NUM_THREADS']='1'
env['LEAN_PATH']=str(out)+os.pathsep+env['LEAN_PATH']
upstream_choices=(
 'linter.style.haveILetI','linter.unusedSectionVars','linter.unnecessarySeqFocus',
 'linter.unnecessarySimpa','linter.unusedSimpArgs','linter.unusedVariables',
 'linter.unusedTactic','linter.unreachableTactic','warn.classDefReducibility')
cmd=['lean','-DwarningAsError=true']+['-D'+n+'=false' for n in upstream_choices]
print(f'Generic compatibility experiment: {len(ordered)} modules; Lean 4.36; one process',flush=True)
for m,f in ordered.items():
 dest=out/(m.replace('.','/')+'.olean')
 dest.parent.mkdir(parents=True,exist_ok=True)
 log=out/(m.replace('.','_')+'.log')
 local_deps=[d for d in re.findall(r'(?m)^\s*(?:public |private |meta )?import\s+([A-Za-z0-9_.]+)',f.read_text()) if d.startswith('HayesCharacters.')]
 dep_mtimes=[(out/(d.replace('.','/')+'.olean')).stat().st_mtime_ns for d in local_deps]
 if dest.is_file() and dest.stat().st_mtime_ns >= max([f.stat().st_mtime_ns,*dep_mtimes]) and log.is_file():
  print(f'cached {m}',flush=True)
  continue
 start=time.monotonic()
 print(f'checking {m}',flush=True)
 with log.open('w') as fp:
  p=subprocess.run(cmd+[f'--root={root}','-o',str(dest),str(f)],cwd=root,env=env,stdout=fp,stderr=subprocess.STDOUT,timeout=600)
 print(f'{m}: exit {p.returncode} ({time.monotonic()-start:.1f}s)',flush=True)
 if p.returncode:
  print('\n'.join(log.read_text(errors='replace').splitlines()[-25:]),flush=True)
  raise SystemExit(p.returncode)
print('All selected generic tower modules passed the compatibility experiment.',flush=True)
