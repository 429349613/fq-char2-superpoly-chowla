"""Audit listed already-built Part63 modules. By default never adds imports to project roots."""
import argparse,re,subprocess
from pathlib import Path
ap=argparse.ArgumentParser()
ap.add_argument('modules',nargs='+')
ap.add_argument('--project',type=Path,default=Path('formal-twin-cloud/lean'))
ap.add_argument('--source',type=Path,default=Path('formal-part63-all-audit.lean'))
ap.add_argument('--log',type=Path,default=Path('formal-part63-all-audit.log'))
opt=ap.parse_args()
project=opt.project.resolve()
src=opt.source.resolve()
log=opt.log.resolve()
names=[]
lines=[]
for short in opt.modules:
    module='Part63'+short
    modsrc=project/'SuperPolyChar2'/f'{module}.lean'
    source=modsrc.read_text()
    built=project/'.lake'/'build'/'lib'/'lean'/'SuperPolyChar2'/f'{module}.olean'
    assert built.is_file() and built.stat().st_mtime_ns >= modsrc.stat().st_mtime_ns, f'not freshly built: {short}'
    lines.append('import SuperPolyChar2.'+module)
    ns=re.findall(r'(?m)^namespace (SuperPolyChar2\.Part63(?:\.[A-Za-z0-9_]+)?)$',source)
    assert len(ns)==1,(short,ns)
    stack=[]
    for line in source.splitlines():
        new=re.fullmatch(r'namespace ([A-Za-z0-9_]+)',line)
        end=re.fullmatch(r'end ([A-Za-z0-9_]+)',line)
        if new:
            stack.append(new[1])
        elif end and stack and stack[-1]==end[1]:
            stack.pop()
        else:
            decl=re.match(r'^(?:noncomputable )?(?:def|abbrev|theorem|lemma|structure) ([A-Za-z0-9_.]+)\b',line)
            if decl:
                names.append('.'.join([ns[0],*stack,decl[1]]))

assert len(set(names))==len(names)
lines.extend('#print axioms '+n for n in names)
src.write_text('\n'.join(lines)+'\n')
with log.open('w') as out:
    p=subprocess.run(['lake','env','lean',str(src)],cwd=project,stdout=out,stderr=subprocess.STDOUT)
text=log.read_text()
if p.returncode or re.search(r'(^|: )warning:|(^|: )error:',text,re.M):
    raise SystemExit(f'compiler did not pass; inspect {log.name}')
approved={'propext','Classical.choice','Quot.sound'}
records={}
for full,deps in re.findall(
    r"'(SuperPolyChar2\.Part63\.[A-Za-z0-9_.]+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
    text):
    records[full]={d.strip() for d in deps.split(',') if d.strip()}
assert set(records)==set(names),(set(names)-set(records),set(records)-set(names))
bad={k:v-approved for k,v in records.items() if v-approved}
if bad: raise SystemExit(f'unapproved dependencies: {bad}')
print(f'{len(opt.modules)} modules, {len(names)} public declarations; 0 unapproved axioms.')
