"""Verify the manual-study group means from the literal spreadsheet XML and decimal numbers."""
from collections import defaultdict
from decimal import Decimal
import json
from pathlib import Path
import sys
import xml.etree.ElementTree as ET
from zipfile import ZipFile


def main():
    here=Path(__file__).parent
    marked=json.loads((here/'market-evidence.json').read_text())['products']
    published=json.loads((here/'manual-results.json').read_text())
    with ZipFile(sys.argv[1]) as z:
        strings=[''.join(el.itertext()) for el in ET.fromstring(z.read('xl/sharedStrings.xml'))]
        sheet=ET.fromstring(z.read('xl/worksheets/sheet1.xml'))
    raw=[]
    for row in sheet.findall('.//{*}sheetData/{*}row')[1:]:
        fields={}
        for cell in row.findall('{*}c'):
            obj=cell.find('{*}v')
            if obj is None: continue
            fields[cell.attrib['r'][0]]=strings[int(obj.text)] if cell.get('t')=='s' else obj.text
        raw.append(fields)
    for key,stat in published['results'].items():
        groups=defaultdict(list)
        for r in raw:
            drug=r['B'].strip().lower()
            if drug not in marked or r['G'][-1] not in '12345' or r['C'] not in ('Constant perfusion','Direct pipetting','Direct pipetting, real experiment samples'):continue
            if Decimal(r['D'])!=10:continue
            if key.startswith('corrected') and not (r.get('E') and 9<=Decimal(r['E'])<=11):continue
            groups[drug,r['G']].append(Decimal(r['F'])*100)
        eligible={key:values for key,values in groups.items() if len(values)>=3}
        eligible={key:values for key,values in eligible.items() if sum(other[0]==key[0] for other in eligible)>=2}
        assert len(eligible)==stat['site_conditions']
        for row in stat['rows']:
            signs=[]
            for site,summary in row['sites'].items():
                values=eligible[row['drug'],site]
                x=sum(values)/len(values)
                assert len(values)==summary['n'] and abs(float(x)-summary['estimate'])<1e-8
                signs.append(x<20)
            assert sum(signs)*(len(signs)-sum(signs))==row['discordant_pairs']
    print('External-study means and discordant calls reproduced from decimal spreadsheet cells.')


if __name__=='__main__':main()
